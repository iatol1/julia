baremodule EscapeAnalysis

export
    analyze_escapes,
    getaliases,
    has_all_escape,
    has_arg_escape,
    has_no_escape,
    has_return_escape,
    has_thrown_escape,
    is_load_forwardable,
    isaliased

using Base: Base

# imports
import Base: !=, ==, copy, delete, delete!, getindex, hash, isempty, setindex!, union!, ∈
# usings
using Core
using Core: Builtin, IntrinsicFunction, SimpleVector, ifelse, sizeof
using Core.IR
using Base: # Base definitions
    !, !==, %, &, *, +, -, :, <, <<, =>, >,
    @__MODULE__, @assert, @eval, @goto, @inbounds, @inline, @isdefined, @label, @noinline,
    @nospecialize, @specialize,
    BitSet, IdDict, IdSet, Pair, UnitRange, Vector, _bits_findnext, append!, empty!,
    enumerate, error, fill!, first, get, hasintersect, haskey, isassigned, isexpr,
    last, length, max, min, missing, objectid, only, println, push!, pushfirst!, resize!,
    |, >>>, ⊻, ∉, ≠, ≤, ≥, ⊆, ⊇, ⊈
using ..Compiler: # Compiler specific definitions
    @show,
    Compiler, HandlerInfo, IRCode, IR_FLAG_NOTHROW, NewNodeInfo, SimpleHandler,
    argextype, block_for_inst, compute_trycatch, fieldcount_noerror, gethandler, has_flag,
    intrinsic_nothrow, is_identity_free_argtype, is_meta_expr_head, is_nothrow,
    isterminator, try_compute_field, try_compute_fieldidx, widenconst

function include(x::String)
    if !isdefined(Base, :end_base_include)
        # During bootstrap, all includes are relative to `base/`
        x = ccall(:jl_prepend_string, Ref{String}, (Any, Any), "ssair/", x)
    end
    Compiler.include(@__MODULE__, x)
end

@nospecialize

"""
    MemoryInfo

Field-content facts for tracked object fields. `MemoryInfo` records whether a
field is uninitialized or which values may be stored in that field; it is
distinct from statement-level `SSAMemoryInfo` load-forwarding facts.
"""
abstract type MemoryInfo end
struct UninitializedMemory <: MemoryInfo end
const AliasedValues = IdSet{Any}
struct AliasedMemory <: MemoryInfo
    # A single alias value (anything valid as an IR element, e.g. `SSAValue`,
    # `Argument`, `GlobalRef`, literals), or an `AliasedValues` may-alias set
    # with at least two entries.
    alias::Any
    maybeundef::Bool # required when `AliasedMemory` is merged with `UninitializedMemory`

    function AliasedMemory(alias::AliasedValues, maybeundef::Bool)
        @assert !isempty(alias) "empty alias sets are not valid memory facts"
        return new(length(alias) == 1 ? only(alias) : alias, maybeundef)
    end
    function AliasedMemory(@nospecialize(alias), maybeundef::Bool)
        return new(alias, maybeundef)
    end
end
x::MemoryInfo == y::MemoryInfo = begin
    @nospecialize
    if x === UninitializedMemory()
        return y === UninitializedMemory()
    else
        x = x::AliasedMemory
        y isa AliasedMemory || return false
        x.maybeundef == y.maybeundef || return false
        xa, ya = x.alias, y.alias
        if xa isa AliasedValues
            ya isa AliasedValues || return false
            length(xa) == length(ya) || return false
            for aval in xa
                aval ∈ ya || return false
            end
        elseif ya isa AliasedValues
            return false
        else
            xa === ya || return false
        end
        return true
    end
end
function copy(x::MemoryInfo)
    @nospecialize
    if x isa AliasedMemory
        (; alias, maybeundef) = x
        return AliasedMemory(alias isa AliasedValues ? copy(alias) : alias, maybeundef)
    end
    return x
end

"""
    ObjectInfo

Memory-content facts attached to an object. `NoMemoryContents` is bottom:
no field-content facts are associated with the object; `HasIndexableFields`
stores per-field `MemoryInfo`; and `UnknownMemoryContents` is top for
untrackable contents.
"""
abstract type ObjectInfo end
struct NoMemoryContents <: ObjectInfo end
struct HasIndexableFields <: ObjectInfo
    fields::Vector{MemoryInfo}
end
struct UnknownMemoryContents <: ObjectInfo end
const ⊥ₒ, ⊤ₒ = NoMemoryContents(), UnknownMemoryContents()
x::ObjectInfo == y::ObjectInfo = begin
    @nospecialize
    x === y && return true
    if x === ⊥ₒ
        return y === ⊥ₒ
    elseif x === ⊤ₒ
        return y === ⊤ₒ
    else
        x = x::HasIndexableFields
        y isa HasIndexableFields || return false
        return x.fields == y.fields
    end
end
function copy(x::ObjectInfo)
    @nospecialize x
    if x isa HasIndexableFields
        return HasIndexableFields(
            MemoryInfo[copy(xfinfo) for xfinfo in x.fields])
    end
    return x
end

abstract type Liveness end
struct BotLiveness <: Liveness end
# `PCLiveness` always contains at least one pc; empty liveness is `BotLiveness`.
struct PCLiveness <: Liveness
    pcs::BitSet
    function PCLiveness(pcs::BitSet)
        @assert !isempty(pcs) "empty pc liveness must be represented as BotLiveness"
        return new(pcs)
    end
end
PCLiveness(pc::Int) = PCLiveness(BitSet(pc))
struct TopLiveness <: Liveness end
const ⊥ₗ, ⊤ₗ = BotLiveness(), TopLiveness()
x::Liveness == y::Liveness = begin
    @nospecialize
    if x === ⊥ₗ
        return y === ⊥ₗ
    elseif x === ⊤ₗ
        return y === ⊤ₗ
    else
        x = x::PCLiveness
        y isa PCLiveness || return false
        return x.pcs == y.pcs
    end
end
pc::Int ∈ x::Liveness = begin
    @nospecialize x
    if x === ⊤ₗ
        return true
    elseif x === ⊥ₗ
        return false
    else
        x = x::PCLiveness
        return pc ∈ x.pcs
    end
end
function isempty(x::Liveness)
    @nospecialize x
    if x === ⊥ₗ
        return true
    elseif x === ⊤ₗ
        return false
    else
        x = x::PCLiveness
        @assert !isempty(x.pcs)
        return false
    end
end
function copy(x::Liveness)
    @nospecialize x
    if x isa PCLiveness
        return PCLiveness(copy(x.pcs))
    end
    return x
end
function delete(x::Liveness, pc::Int)
    @nospecialize x
    if x isa PCLiveness && pc ∈ x.pcs
        length(x.pcs) == 1 && return ⊥ₗ
        pcs = copy(x.pcs)
        delete!(pcs, pc)
        return PCLiveness(pcs)
    end
    return x
end

@specialize

"""
    x::EscapeInfo

A lattice for escape information, which holds the following properties:
- `x.ReturnEscape::Bool`: indicates `x` can escape to the caller via return
- `x.ThrownEscape::Bool`: indicates `x` may be thrown as an exception
- `x.ObjectInfo::ObjectInfo`: records memory-content facts attached to tracked
  fields of `x`:
  * `x.ObjectInfo::NoMemoryContents` represents the absence of field facts for `x`
  * `x.ObjectInfo::UnknownMemoryContents` indicates the fields of `x` can't be analyzed,
    e.g. the type of `x` is not known or is not concrete and thus its fields
    can't be known precisely
  * `x.ObjectInfo::HasIndexableFields` records per-field `MemoryInfo` facts
    for object `x` with precise index information
- `x.Liveness::Liveness`: records SSA statement numbers where `x` should be live, e.g.
  to be used as a call argument, to be returned to a caller, or preserved for `:foreigncall`:
  * `x.Liveness::BotLiveness`: `x` is never used in this call frame (the bottom);
    empty `PCLiveness` is represented by this value
  * `0 ∈ x.Liveness` also has the special meaning that it's a call argument of the currently
    analyzed call frame (and thus it's visible from a caller immediately).
  * `pc ∈ x.Liveness`: `x` may be used at the SSA statement at `pc`
  * `x.Liveness::TopLiveness`: `x` may be used at arbitrary points of this call frame (the top)

There are utility constructors to create common `EscapeInfo`s, e.g.,
- `NoEscape()`: the bottom(-like) element of this lattice, meaning it won't escape to anywhere
- `AllEscape()`: the topmost element of this lattice, meaning it will escape to everywhere

`analyze_escapes` will transition these elements from the bottom to the top,
in the same direction as Julia's native type inference routine.
An abstract state will be initialized with the bottom(-like) elements:
- the call arguments are initialized as `ArgEscape()`, whose `Liveness` property includes `0`
  to indicate that it is passed as a call argument and visible from a caller immediately
- the other states are initialized as `NoEscape()`
"""
struct EscapeInfo
    ReturnEscape::Bool
    ThrownEscape::Bool
    ObjectInfo::ObjectInfo
    Liveness::Liveness

    function EscapeInfo(
        ReturnEscape::Bool,
        ThrownEscape::Bool,
        ObjectInfo::ObjectInfo,
        Liveness::Liveness)
        return new(
            ReturnEscape,
            ThrownEscape,
            ObjectInfo,
            Liveness)
    end
    function EscapeInfo(
        x::EscapeInfo;
        ReturnEscape::Bool = x.ReturnEscape,
        ThrownEscape::Bool = x.ThrownEscape,
        ObjectInfo = x.ObjectInfo,
        Liveness = x.Liveness)
        return EscapeInfo(ReturnEscape, ThrownEscape, ObjectInfo, Liveness)
    end
end

function copy(x::EscapeInfo)
    return EscapeInfo(
        x.ReturnEscape,
        x.ThrownEscape,
        copy(x.ObjectInfo),
        copy(x.Liveness))
end

ArgLiveness() = PCLiveness(0)

NoEscape() = EscapeInfo(false, false, ⊥ₒ, ⊥ₗ)
ArgEscape() = EscapeInfo(false, false, ⊤ₒ, ArgLiveness())
AllEscape() = EscapeInfo(true, true, ⊤ₒ, ⊤ₗ)

const ⊥, ⊤ = NoEscape(), AllEscape()

# Convenience names for some ⊑ₑ queries
function is_not_analyzed(x::EscapeInfo)
    if x.Liveness === BotLiveness()
        @assert !x.ThrownEscape && !x.ReturnEscape && x.ObjectInfo === NoMemoryContents()
        return true
    else
        return false
    end
end
has_no_escape(x::EscapeInfo) = !x.ReturnEscape && !x.ThrownEscape && 0 ∉ x.Liveness
has_arg_escape(x::EscapeInfo) = 0 ∈ x.Liveness
has_return_escape(x::EscapeInfo) = x.ReturnEscape
has_return_escape(x::EscapeInfo, pc::Int) = x.ReturnEscape && pc ∈ x.Liveness
has_thrown_escape(x::EscapeInfo) = x.ThrownEscape
function has_all_escape(x::EscapeInfo)
    if x.Liveness === TopLiveness() # top-liveness == this object may exist anywhere
        @assert x.ThrownEscape && x.ReturnEscape && x.ObjectInfo === UnknownMemoryContents()
        return true
    else
        return false
    end
end

# utility lattice constructors
ignore_argescape(x::EscapeInfo) = EscapeInfo(x; Liveness=delete(x.Liveness, 0))
ignore_thrownescapes(x::EscapeInfo) = EscapeInfo(x; ThrownEscape=false)
ignore_objectinfo(x::EscapeInfo) = EscapeInfo(x; ObjectInfo=⊥ₒ)
ignore_liveness(x::EscapeInfo) = EscapeInfo(x; Liveness=⊥ₗ)

# we need to make sure this `==` operator corresponds to lattice equality rather than object equality,
# otherwise `propagate_changes` can't detect the convergence
x::EscapeInfo == y::EscapeInfo = begin
    # fast path: better to avoid top comparison
    x === y && return true
    x.ReturnEscape === y.ReturnEscape || return false
    x.ThrownEscape === y.ThrownEscape || return false
    x.ObjectInfo == y.ObjectInfo || return false
    x.Liveness == y.Liveness || return false
    return true
end

# Alias values are IR operands compared by identity. Hash sets independently
# of iteration order and avoid calling arbitrary user-defined hash methods.
function hash(x::AliasedMemory, h::UInt)
    alias = x.alias
    if alias isa AliasedValues
        id = UInt(0)
        for val in alias
            id ⊻= objectid(val)
        end
    else
        id = objectid(alias)
    end
    return hash(id, hash(x.maybeundef, h))
end
hash(x::HasIndexableFields, h::UInt) = hash(x.fields, h)
hash(x::PCLiveness, h::UInt) = hash(x.pcs, h)

const hashei_seed = 0x2fe2deaeb40ac445 % UInt
function hash(x::EscapeInfo, h::UInt)
    h = hash(x.ReturnEscape, h ⊻ hashei_seed)
    h = hash(x.ThrownEscape, h)
    h = hash(x.ObjectInfo, h)
    return hash(x.Liveness, h)
end

"""
    x::EscapeInfo ⊑ₑ y::EscapeInfo -> Bool

The non-strict partial order over [`EscapeInfo`](@ref).
"""
x::EscapeInfo ⊑ₑ y::EscapeInfo = begin
    # fast path: better to avoid top comparison
    if x === ⊥
        return true
    elseif x === ⊤
        return y === ⊤
    elseif y === ⊥
        return false
    elseif y === ⊤
        return true
    end
    x.ReturnEscape ≤ y.ReturnEscape || return false
    x.ThrownEscape ≤ y.ThrownEscape || return false
    x.ObjectInfo ⊑ₒ y.ObjectInfo || return false
    x.Liveness ⊑ₗ y.Liveness || return false
    return true
end

x::Liveness ⊑ₗ y::Liveness = begin
    @nospecialize
    if x === ⊥ₗ
        return true
    elseif x === ⊤ₗ
        return y === ⊤ₗ
    elseif y === ⊥ₗ
        return false
    elseif y === ⊤ₗ
        return true
    else
        x, y = x::PCLiveness, y::PCLiveness
        return x.pcs ⊆ y.pcs
    end
end

# `HasIndexableFields.fields` vectors are prefix-ordered. Missing trailing fields
# represent absent/no field facts, not unknown contents. If memory cannot be
# tracked precisely, represent it as `UnknownMemoryContents` (`⊤ₒ`) instead.
x::ObjectInfo ⊑ₒ y::ObjectInfo = begin
    @nospecialize
    if x === ⊥ₒ
        return true
    elseif x === ⊤ₒ
        return y === ⊤ₒ
    elseif y === ⊥ₒ
        return false
    elseif y === ⊤ₒ
        return true
    else
        x, y = x::HasIndexableFields, y::HasIndexableFields
        xfields, yfields = x.fields, y.fields
        xn, yn = length(xfields), length(yfields)
        xn ≤ yn || return false
        for i in 1:xn
            xfields[i] ⊑ₘ yfields[i] || return false
        end
        return true
    end
end

# `AliasedMemory.alias` is normalized: an `AliasedValues` set is a proper
# may-alias set with at least two entries. Empty sets are invalid, and singleton
# may-alias sets are represented as a direct must/single alias value rather than
# as an `IdSet`. `UninitializedMemory()` is below any `AliasedMemory(_, true)`,
# matching the join that marks merged initialized/uninitialized facts as maybe
# undefined.
x::MemoryInfo ⊑ₘ y::MemoryInfo = begin
    @nospecialize
    if x === UninitializedMemory()
        return y === UninitializedMemory() || (y isa AliasedMemory && y.maybeundef)
    elseif y === UninitializedMemory()
        return false
    else
        x, y = x::AliasedMemory, y::AliasedMemory
        xa, ya = x.alias, y.alias
        if !(xa isa AliasedValues)
            if ya isa AliasedValues
                xa ∈ ya || return false
            else
                xa === ya || return false
            end
        elseif ya isa AliasedValues
            for aval in xa
                aval ∈ ya || return false
            end
        else
            return false
        end
        if x.maybeundef
            y.maybeundef || return false
        end
        return true
    end
end

"""
    x::EscapeInfo ⊏ₑ y::EscapeInfo -> Bool

The strict partial order over [`EscapeInfo`](@ref).
This is defined as the irreflexive kernel of `⊑ₑ`.
"""
x::EscapeInfo ⊏ₑ y::EscapeInfo = x ⊑ₑ y && !(y ⊑ₑ x)

"""
    x::EscapeInfo ⋤ₑ y::EscapeInfo -> Bool

This order could be used as a slightly more efficient version of the strict order `⊏ₑ`,
where we can safely assume `x ⊑ₑ y` holds.
"""
x::EscapeInfo ⋤ₑ y::EscapeInfo = !(y ⊑ₑ x)

"""
    x::EscapeInfo ⊔ₑꜝ y::EscapeInfo -> (xy::EscapeInfo, changed::Bool)

Computes the join of `x` and `y` in the partial order defined by [`EscapeInfo`](@ref).
This operation is destructive and modifies `x` in place.
`changed` indicates whether the join result is different from `x`.
"""
x::EscapeInfo ⊔ₑꜝ y::EscapeInfo = begin
    # fast path: better to avoid top join
    if x === ⊥
        if y === ⊥
            return ⊥, false
        else
            return copy(y), true
        end
    elseif x === ⊤
        return ⊤, false
    elseif y === ⊥
        return x, false
    elseif y === ⊤
        return ⊤, true # x !== ⊤
    end
    changed = false
    ReturnEscape = x.ReturnEscape | y.ReturnEscape
    changed |= x.ReturnEscape < ReturnEscape
    ThrownEscape = x.ThrownEscape | y.ThrownEscape
    changed |= x.ThrownEscape < y.ThrownEscape
    ObjectInfo, changed′ = x.ObjectInfo ⊔ₒꜝ y.ObjectInfo
    changed |= changed′
    Liveness, changed′ = x.Liveness ⊔ₗꜝ y.Liveness
    changed |= changed′
    xy = EscapeInfo(
        ReturnEscape,
        ThrownEscape,
        ObjectInfo,
        Liveness)
    return xy, changed
end
x::EscapeInfo ⊔ₑ y::EscapeInfo = first(copy(x) ⊔ₑꜝ y)

x::Liveness ⊔ₗꜝ y::Liveness = begin
    @nospecialize
    if x === ⊥ₗ
        if y === ⊥ₗ
            return ⊥ₗ, false
        else
            return copy(y), true
        end
    elseif x === ⊤ₗ
        return ⊤ₗ, false
    elseif y === ⊥ₗ
        return x, false
    elseif y === ⊤ₗ
        return ⊤ₗ, true # x !== ⊤ₗ
    end
    x, y = x::PCLiveness, y::PCLiveness
    if x.pcs ⊇ y.pcs
        return x, false
    end
    union!(x.pcs, y.pcs)
    return x, true
end
x::Liveness ⊔ₗ y::Liveness = (@nospecialize; first(copy(x) ⊔ₗꜝ y))

x::ObjectInfo ⊔ₒꜝ y::ObjectInfo = begin
    @nospecialize
    if x === ⊥ₒ
        if y === ⊥ₒ
            return ⊥ₒ, false
        else
            return copy(y), true
        end
    elseif x === ⊤ₒ
        return ⊤ₒ, false
    elseif y === ⊥ₒ
        return x, false
    elseif y === ⊤ₒ
        return ⊤ₒ, true # x !== ⊤ₒ
    end
    x, y = x::HasIndexableFields, y::HasIndexableFields
    xfields, yfields = x.fields, y.fields
    xn, yn = length(xfields), length(yfields)
    nmax, nmin = max(xn, yn), min(xn, yn)
    changed = false
    if xn < nmax
        resize!(xfields, nmax)
        changed = true
    end
    for i in 1:nmax
        if nmin < i
            if xn < nmax
                xfields[i] = copy(yfields[i])
            end
        else
            xfields[i], changed′ = xfields[i] ⊔ₘꜝ yfields[i]
            changed |= changed′
        end
    end
    return x, changed
end
x::ObjectInfo ⊔ₒ y::ObjectInfo = (@nospecialize; first(copy(x) ⊔ₒꜝ y))

x::MemoryInfo ⊔ₘꜝ y::MemoryInfo = begin
    @nospecialize
    if x === UninitializedMemory()
        if y === UninitializedMemory()
            return UninitializedMemory(), false
        else
            return AliasedMemory(copy(y::AliasedMemory).alias, true), true
        end
    end
    x = x::AliasedMemory
    if y === UninitializedMemory()
        maybeundef = true
        return AliasedMemory(x.alias, maybeundef), x.maybeundef < maybeundef
    end
    y = y::AliasedMemory
    xa, ya = x.alias, y.alias
    if xa isa AliasedValues
        # `⊔ₘꜝ` destructively updates the left-hand memory fact, so extend
        # `x`'s may-alias set in-place when it already has one.
        alias = xa
        if ya isa AliasedValues
            changed = false
            for aval in ya
                if aval ∉ alias
                    push!(alias, aval)
                    changed = true
                end
            end
        else
            changed = ya ∉ alias
            changed && push!(alias, ya)
        end
    elseif ya isa AliasedValues
        # Do not mutate `y`'s memory fact. The result changes from `x`'s
        # singleton alias to a may-alias set even if `xa` is already in `ya`.
        alias = copy(ya)
        xa ∈ alias || push!(alias, xa)
        changed = true
    else
        changed = xa !== ya
        alias = changed ? AliasedValues((xa, ya)) : xa
    end
    maybeundef = x.maybeundef | y.maybeundef
    changed |= x.maybeundef < maybeundef
    return AliasedMemory(alias, maybeundef), changed
end
x::MemoryInfo ⊔ₘ y::MemoryInfo = (@nospecialize; first(copy(x) ⊔ₘꜝ y))

# A sparse persistent table over the dense index range 0:nargs+nstmts.
# A block takes a snapshot by retaining the root. A write replaces only the
# path to its leaf. EscapeInfo (including its mutable fields) is read-only
# once stored, so analyzing one successor cannot modify another's input.
#
# The leaves form a union-find forest local to this snapshot. Only roots
# store escape information. Other members store the index of their parent.
struct EscapeRoot
    rank::Int
    info::EscapeInfo
end

# Give nodes identity so `===` can skip a shared subtree in constant time.
# Consume two bits per level, visiting children in ascending index order.
mutable struct EscapeNode
    const a::Union{Nothing,EscapeNode,EscapeRoot,Int}
    const b::Union{Nothing,EscapeNode,EscapeRoot,Int}
    const c::Union{Nothing,EscapeNode,EscapeRoot,Int}
    const d::Union{Nothing,EscapeNode,EscapeRoot,Int}
end
const EscapeTable = Union{Nothing,EscapeNode,EscapeRoot,Int}
const EMPTY_NODE = EscapeNode(nothing, nothing, nothing, nothing)

# Shift to the highest pair of bits in the inclusive upper bound.
# Index zero needs one level even when there are no arguments or statements.
@inline top_shift(n::Int) = (8*sizeof(Int) - 1 - Base.leading_zeros(n | 1)) & -2

mutable struct BlockEscapeState{Sealed}
    escapes::EscapeTable
    const nargs::Int
    const nstmts::Int
end
BlockEscapeState(nargs::Int, nstmts::Int) = BlockEscapeState{false}(nothing, nargs, nstmts)
BlockEscapeState{Sealed}(bbstate::BlockEscapeState) where Sealed =
    BlockEscapeState{Sealed}(bbstate.escapes, bbstate.nargs, bbstate.nstmts)
copy(bbstate::BlockEscapeState{Sealed}) where Sealed = BlockEscapeState{Sealed}(bbstate)

@inline function getchild(node::EscapeNode, slot::Int)
    slot == 0 && return node.a
    slot == 1 && return node.b
    slot == 2 && return node.c
    return node.d
end

function getentry(state::BlockEscapeState, idx::Int)
    hi = state.nargs + state.nstmts
    @assert 0 ≤ idx ≤ hi
    node = state.escapes
    shift = top_shift(hi)
    while node isa EscapeNode
        slot = (idx >>> shift) & 3
        node = getchild(node, slot)
        shift -= 2
    end
    return node
end

function setentry(node::EscapeTable, shift::Int, idx::Int, entry::Union{Int,EscapeRoot})
    @nospecialize node
    old = node === nothing ? EMPTY_NODE : (node::EscapeNode)
    slot = (idx >>> shift) & 3
    child = shift == 0 ? entry : setentry(getchild(old, slot), shift-2, idx, entry)
    slot == 0 && return EscapeNode(child, old.b, old.c, old.d)
    slot == 1 && return EscapeNode(old.a, child, old.c, old.d)
    slot == 2 && return EscapeNode(old.a, old.b, child, old.d)
    return EscapeNode(old.a, old.b, old.c, child)
end
function setentry!(state::BlockEscapeState{false}, idx::Int, entry::Union{Int,EscapeRoot})
    hi = state.nargs + state.nstmts
    @assert 0 ≤ idx ≤ hi
    state.escapes = setentry(state.escapes, top_shift(hi), idx, entry)
    return nothing
end

# Union by rank bounds the depth without path compression, which would
# require copying paths in the persistent table even for read-only queries.
function escape_root(state::BlockEscapeState, idx::Int)
    entry = getentry(state, idx)
    while entry isa Int
        idx = entry
        entry = getentry(state, idx)
    end
    return idx, entry
end

function getindex(bbstate::BlockEscapeState, @nospecialize(x))
    xidx = iridx(x, bbstate)
    return xidx === nothing ? nothing : bbstate[xidx]
end
function getindex(state::BlockEscapeState{Sealed}, idx::Int) where Sealed
    root, entry = escape_root(state, idx)
    entry === nothing || return entry.info
    return 1 ≤ root ≤ state.nargs ? ArgEscape() : Sealed ? nothing : ⊥
end
function setindex!(bbstate::BlockEscapeState, xinfo::EscapeInfo, @nospecialize(x))
    xidx = iridx(x, bbstate)
    if xidx !== nothing
        bbstate[xidx] = xinfo
    end
    return bbstate
end
function setindex!(state::BlockEscapeState{Sealed}, info::EscapeInfo, idx::Int) where Sealed
    Sealed && error("This BlockEscapeState is sealed")
    root, entry = escape_root(state, idx)
    if entry === nothing
        setentry!(state, root, EscapeRoot(0, info))
    elseif entry.info !== info
        setentry!(state, root, EscapeRoot(entry.rank, info))
    end
    return info
end

# Compare snapshots structurally. The dataflow join below compares alias
# relations independently of which root each predecessor chose.
x::EscapeRoot == y::EscapeRoot = x.rank == y.rank && x.info == y.info
x::EscapeNode == y::EscapeNode = x === y || (x.a == y.a && x.b == y.b && x.c == y.c && x.d == y.d)
hash(x::EscapeRoot, h::UInt) = hash(x.info, hash(x.rank, h))
hash(x::EscapeNode, h::UInt) = hash(x.a, hash(x.b, hash(x.c, hash(x.d, h))))
function (bbstate1::BlockEscapeState{Sealed1} == bbstate2::BlockEscapeState{Sealed2}) where {Sealed1,Sealed2}
    return Sealed1 == Sealed2 &&
           bbstate1.escapes == bbstate2.escapes &&
           bbstate1.nargs == bbstate2.nargs &&
           bbstate1.nstmts == bbstate2.nstmts
end

hash(x::BlockEscapeState{Sealed}, h::UInt) where Sealed =
    hash(x.escapes, hash(x.nstmts, hash(x.nargs, hash(Sealed, h))))

const AnalyzableIRElement = Union{Argument,SSAValue}

"""
    iridx(x, bbstate::BlockEscapeState) -> xidx::Union{Int,Nothing}

Tries to convert analyzable IR element `x::AnalyzableIRElement` to
its unique identifier number `xidx` that is valid in the analysis context of `bbstate`.
Returns `nothing` if `x` isn't maintained by `bbstate` and thus unanalyzable (e.g. `x::GlobalRef`).

`irval` is the inverse function of `iridx` (not formally), i.e.
`irval(iridx(x::AnalyzableIRElement, state), state) === x`.
"""
iridx(@nospecialize(x), bbstate::BlockEscapeState) = iridx(x, bbstate.nargs, bbstate.nstmts)
function iridx(@nospecialize(x), nargs::Int, nstmts::Int)
    if isa(x, Argument)
        xidx = x.n
        @assert 1 ≤ xidx ≤ nargs "invalid Argument"
    elseif isa(x, SSAValue)
        xidx = x.id + nargs
        @assert nargs < xidx ≤ nargs + nstmts "invalid SSAValue"
    else
        return nothing
    end
    return xidx
end

"""
    irval(xidx::Int, bbstate::BlockEscapeState) -> x::AnalyzableIRElement

Converts its unique identifier number `xidx` to the original IR element `x::AnalyzableIRElement`
that is analyzable in the context of `bbstate`.

`iridx` is the inverse function of `irval` (not formally), i.e.
`iridx(irval(xidx, state), state) === xidx`.
"""
irval(xidx::Int, bbstate::BlockEscapeState) = irval(xidx, bbstate.nargs, bbstate.nstmts)
function irval(xidx::Int, nargs::Int, nstmts::Int)
    if xidx ≤ nargs
        return Argument(xidx)
    elseif xidx ≤ nargs + nstmts
        return SSAValue(xidx - nargs)
    else
        error("invalid xidx")
    end
end

abstract type Change end
const Changes = Vector{Change}

# Statement-level load-forwarding information keyed by SSA statement pc. This is
# intentionally not the same lattice as `MemoryInfo`, which tracks field contents
# for object fields. For a load at `pc`, `ssamemoryinfo[pc]` is one of:
# - `ConflictedMemory()`: multiple or maybe-undefined field facts prevent forwarding
# - `UnknownMemory()`: the object/field memory could not be analyzed precisely
# - `UninitializedMemory()`: the loaded field is definitely uninitialized
# - a direct alias value: the load can be forwarded to that value
const SSAMemoryInfo = IdDict{Int,Any}
# TODO CFG-aware load-forwarding facts:
# By incorporating some form of CFG information into `SSAMemoryInfo`, it becomes possible
# to enable load-forwarding even in cases where conflicts occur by inserting φ-nodes.
struct ConflictedMemory end # marker for a load whose source aliases conflict
struct UnknownMemory end    # marker for a load from unanalyzable memory

const LINEAR_BBESCAPES = Union{Bool,BlockEscapeState{false}}[false]

# Disjoint alias sets over the dense IR value index space. This is deliberately
# specialized for escape analysis: EA frequently needs to iterate all members of
# one alias set, so each root owns a materialized member vector once the set
# becomes non-singleton.
#
# Invariant:
# - root `r`: `sizes[r]` is the number of members in the set rooted at `r`
# - non-root `x`: `sizes[x] == 0` and `members[x] === nothing`
# - singleton root `r`: `sizes[r] == 1` and `members[r] === nothing`
# - non-singleton root `r`: `members[r]` contains exactly all set members
struct AliasSet
    parents::Vector{Int}
    sizes::Vector{Int}
    members::Vector{Union{Nothing,Vector{Int}}}
end
function AliasSet(n::Int)
    parents = Vector{Int}(undef, n)
    sizes = fill!(Vector{Int}(undef, n), 1)
    members = fill!(Vector{Union{Nothing,Vector{Int}}}(undef, n), nothing)
    for i = 1:n
        parents[i] = i
    end
    return AliasSet(parents, sizes, members)
end
@inline function find_alias_root!(aliasset::AliasSet, xidx::Int)
    parents = aliasset.parents
    @inbounds root = parents[xidx]
    @inbounds if parents[root] ≠ root
        parents[xidx] = root = _find_alias_root!(parents, root)
    end
    return root
end
function _find_alias_root!(parents::Vector{Int}, xidx::Int)
    @inbounds root = parents[xidx]
    @inbounds if parents[root] ≠ root
        parents[xidx] = root = _find_alias_root!(parents, root)
    end
    return root
end
function union_alias_roots!(aliasset::AliasSet, xroot::Int, yroot::Int)
    @assert aliasset.parents[xroot] == xroot
    @assert aliasset.parents[yroot] == yroot
    @assert xroot ≠ yroot
    (; parents, sizes, members) = aliasset
    xsize, ysize = sizes[xroot], sizes[yroot]
    if xsize < ysize
        xroot, yroot = yroot, xroot
        xsize, ysize = ysize, xsize
    end
    parents[yroot] = xroot
    sizes[xroot] = xsize + ysize
    sizes[yroot] = 0
    if xsize == 1
        @assert ysize == 1
        members[xroot] = Int[xroot, yroot]
    else
        xmembers = members[xroot]
        @assert xmembers !== nothing
        if ysize == 1
            push!(xmembers, yroot)
        else
            ymembers = members[yroot]
            @assert ymembers !== nothing
            append!(xmembers, ymembers)
        end
    end
    members[yroot] = nothing
    return xroot
end

# Keep one reference to the analysis state across callbacks and recursive
# joins. Passing this large record by value can allocate a box at each call.
mutable struct AnalysisState{GetEscapeCache}
    const ir::IRCode
    const nargs::Int
    const nstmts::Int
    const new_nodes_map::Union{Nothing,IdDict{Int,Vector{Pair{Int,NewNodeInfo}}}}
    # escape states for each basic block:
    # - `bbescape === false` indicates the state for the block has not been initialized
    # - `bbescape === true` indicates the state for the block is known to be identical to
    #   the state of its single predecessor
    const bbescapes::Vector{Union{Bool,BlockEscapeState{false}}}
    const aliasset::AliasSet
    const get_escape_cache::GetEscapeCache
    #= results =#
    const retescape::BlockEscapeState{false}
    const ssamemoryinfo::SSAMemoryInfo
    #= temporary states =#
    const currstate::BlockEscapeState{false}                 # the state currently being analyzed
    const changes::Changes                                   # changes made at the current statement
    const visited::BitSet
    const handler_info::Union{Nothing,HandlerInfo{SimpleHandler}}
end
function AnalysisState(ir::IRCode, nargs::Int, get_escape_cache)
    nstmts = length(ir.stmts) + length(ir.new_nodes)
    if isempty(ir.new_nodes)
        new_nodes_map = nothing
    else
        new_nodes_map = IdDict{Int,Vector{Pair{Int,NewNodeInfo}}}()
        for (i, nni) in enumerate(ir.new_nodes.info)
            if haskey(new_nodes_map, nni.pos)
                push!(new_nodes_map[nni.pos], i => nni)
            else
                new_nodes_map[nni.pos] = Pair{Int,NewNodeInfo}[i => nni]
            end
        end
    end
    nbbs = length(ir.cfg.blocks)
    if nbbs == 1 # optimization for linear control flow
        bbescapes = LINEAR_BBESCAPES # avoid unnecessary allocation
        retescape = currstate = BlockEscapeState(nargs, nstmts) # no need to maintain a separate state
    else
        bbescapes = fill!(Vector{Union{Bool,BlockEscapeState{false}}}(undef, nbbs), false)
        retescape = BlockEscapeState(nargs, nstmts)
        currstate = BlockEscapeState(nargs, nstmts)
    end
    retescape[0] = ⊥
    aliasset = AliasSet(nargs + nstmts)
    ssamemoryinfo = IdDict{Int,Any}()
    changes = Changes()
    visited = BitSet()
    handler_info = compute_trycatch(ir)
    return AnalysisState(ir, nargs, nstmts, new_nodes_map,
        bbescapes, aliasset, get_escape_cache, retescape, ssamemoryinfo,
        currstate, changes, visited, handler_info)
end

# Enumeration is method-wide. When emitting changes, consult the current
# block instead so an alias discovered on another path is still recorded.
function getaliases(astate::AnalysisState, x::AnalyzableIRElement)
    aliases = getaliases(astate, iridx(x, astate.nargs, astate.nstmts))
    aliases === nothing && return nothing
    return (irval(aidx, astate.nargs, astate.nstmts) for aidx in aliases)
end
function getaliases(aliasset::AliasSet, nargs::Int, nstmts::Int, x::AnalyzableIRElement)
    aliases = getaliases(aliasset, iridx(x, nargs, nstmts))
    aliases === nothing && return nothing
    return (irval(aidx, nargs, nstmts) for aidx in aliases)
end
getaliases(astate::AnalysisState, xidx::Int) = getaliases(astate.aliasset, xidx)
function getaliases(aliasset::AliasSet, xidx::Int)
    xroot, hasalias = getaliasroot!(aliasset, xidx)
    hasalias || return nothing
    aliases = aliasset.members[xroot]
    @assert aliases !== nothing "missing alias group"
    return aliases
end
@inline function getaliasroot!(aliasset::AliasSet, xidx::Int)
    root = find_alias_root!(aliasset, xidx)
    return root, aliasset.sizes[root] > 1
end

isaliased(astate::AnalysisState, x::AnalyzableIRElement, y::AnalyzableIRElement) =
    isaliased(astate, iridx(x, astate.currstate), iridx(y, astate.currstate))
isaliased(aliasset::AliasSet, nargs::Int, nstmts::Int, x::AnalyzableIRElement, y::AnalyzableIRElement) =
    isaliased(aliasset, iridx(x, nargs, nstmts), iridx(y, nargs, nstmts))
isaliased(astate::AnalysisState, xidx::Int, yidx::Int) =
    first(escape_root(astate.currstate, xidx)) == first(escape_root(astate.currstate, yidx))
isaliased(aliasset::AliasSet, xidx::Int, yidx::Int) =
    find_alias_root!(aliasset, xidx) == find_alias_root!(aliasset, yidx)

"""
    eresult::EscapeResult

Extended lattice that maps arguments and SSA values to escape information represented as [`EscapeInfo`](@ref).
Escape information imposed on SSA IR element `x` can be retrieved by `eresult[x]`.
"""
struct EscapeResult
    nargs::Int
    nstmts::Int
    bbescapes::Vector{Union{Bool,BlockEscapeState{true}}}
    aliasset::AliasSet
    retescape::BlockEscapeState{true}
    ssamemoryinfo::SSAMemoryInfo
    function EscapeResult(astate::AnalysisState)
        bbescapes = Union{Bool,BlockEscapeState{true}}[bbstate isa Bool ?
            bbstate : BlockEscapeState{true}(bbstate) for bbstate in astate.bbescapes]
        retescape = BlockEscapeState{true}(astate.retescape)
        return new(astate.nargs, astate.nstmts, bbescapes, astate.aliasset, retescape, astate.ssamemoryinfo)
    end
end
getindex(eresult::EscapeResult, @nospecialize(x)) = getindex(eresult.retescape, x)
getaliases(eresult::EscapeResult, x::AnalyzableIRElement) =
    getaliases(eresult.aliasset, eresult.nargs, eresult.nstmts, x)
getaliases(eresult::EscapeResult, xidx::Int) = getaliases(eresult.aliasset, xidx)
isaliased(eresult::EscapeResult, x::AnalyzableIRElement, y::AnalyzableIRElement) =
    isaliased(eresult.aliasset, eresult.nargs, eresult.nstmts, x, y)
isaliased(eresult::EscapeResult, xidx::Int, yidx::Int) = isaliased(eresult.aliasset, xidx, yidx)

function is_load_forwardable((; ssamemoryinfo)::EscapeResult, pc::Int)
    memoryinfo = get(ssamemoryinfo, pc, UnknownMemory())
    return memoryinfo !== ConflictedMemory() && memoryinfo !== UnknownMemory()
end

"""
    analyze_escapes(ir::IRCode, nargs::Int, get_escape_cache) -> eresult::EscapeResult

Analyzes escape information in `ir`:
- `nargs`: the number of actual arguments of the analyzed call
- `get_escape_cache(::MethodInstance) -> Union{Bool,ArgEscapeCache}`:
  retrieves cached argument escape information
"""
function analyze_escapes(ir::IRCode, nargs::Int, get_escape_cache)
    currbb = 1
    bbs = ir.cfg.blocks
    W = BitSet()
    W.offset = 0 # for _bits_findnext
    astate = AnalysisState(ir, nargs, get_escape_cache)
    (; new_nodes_map, currstate) = astate
    last_return = nothing

    while true
        local nextbb::Int, nextcurrbb::Int
        bbstart, bbend = first(bbs[currbb].stmts), last(bbs[currbb].stmts)
        for pos = bbstart:bbend
            pc = pos
            local new_nodes_counter::Int = 0
            if new_nodes_map === nothing || !haskey(new_nodes_map, pc)
                stmt = ir[SSAValue(pc)][:stmt]
                isterminator = pc == bbend
            else
                new_nodes = new_nodes_map[pc]
                attach_before_idxs = Int[i for (i, nni) in new_nodes if !nni.attach_after]
                attach_after_idxs  = Int[i for (i, nni) in new_nodes if nni.attach_after]
                na, nb = length(attach_after_idxs), length(attach_before_idxs)
                n_nodes = new_nodes_counter = na + nb + 1 # +1 for this statement
                @label analyze_new_node
                curridx = n_nodes - new_nodes_counter + 1
                if curridx ≤ nb
                    pc = length(ir.stmts) + attach_before_idxs[curridx]
                elseif curridx == nb + 1
                    pc = pos
                else
                    @assert curridx ≤ n_nodes
                    pc = length(ir.stmts) + attach_after_idxs[curridx - nb - 1]
                end
                stmt = ir[SSAValue(pc)][:stmt]
                isterminator = pos == bbend && curridx == n_nodes
                new_nodes_counter -= 1
            end

            if isterminator
                # if this is the last statement of the current block, handle the control-flow
                if stmt isa GotoNode
                    succs = bbs[currbb].succs
                    @assert length(succs) == 1 "GotoNode with multiple successors"
                    nextbb = only(succs)
                    @goto propagate_state
                elseif stmt isa GotoIfNot
                    condval = stmt.cond
                    if condval === true
                        @goto fall_through
                    else
                        succs = bbs[currbb].succs
                        if length(succs) == 1
                            nextbb = only(succs)
                            @assert condval === false || stmt.dest == nextbb "Invalid GotoIfNot"
                            @goto propagate_state
                        end
                        @assert length(succs) == 2 "GotoIfNot with ≥2 successors"
                        truebb = currbb + 1
                        falsebb = succs[1] == truebb ? succs[2] : succs[1]
                        if condval === false
                            nextbb = falsebb
                            @goto propagate_state
                        end
                        falseret = propagate_bbstate!(astate, currstate, falsebb, #=allow_direct_propagation=#!(@isdefined nextcurrbb))
                        if falseret === nothing
                            @assert currbb == only(bbs[falsebb].preds)
                            nextcurrbb = falsebb
                        elseif falseret
                            push!(W, falsebb)
                        end
                        @goto fall_through
                    end
                elseif stmt isa ReturnNode
                    if isdefined(stmt, :val)
                        add_return_escape_change!(astate, stmt.val)
                        if !isempty(astate.changes)
                            apply_changes!(astate, pc)
                            empty!(astate.changes)
                        end
                    end
                    if length(bbs) == 1 # see the constructor of `AnalysisState`
                        @assert astate.retescape === currstate # `astate.retescape` has been updated in-place
                    else
                        # The return summary only grows. Unchanged subtrees of the
                        # previous exit have already been merged into it.
                        propagate_bbstate!(astate, astate.retescape, currstate, last_return)
                        last_return = currstate.escapes
                    end
                    if isdefined(stmt, :val)
                        # Accumulate the escape information of the return value
                        # so that it can be expanded in the caller context.
                        retval = stmt.val
                        if retval isa Union{GlobalRef,Core.BindingPartition}
                            astate.retescape[0] = ⊤
                        elseif retval isa SSAValue || retval isa Argument
                            retinfo = currstate[retval]
                            astate.retescape[0] = astate.retescape[0] ⊔ₑ retinfo
                        end
                    end
                    @goto next_bb
                elseif stmt isa EnterNode
                    @goto fall_through
                elseif isexpr(stmt, :leave)
                    @goto fall_through
                end
                # fall through terminator – treat as a regular statement
            end

            # process non control-flow statements
            analyze_stmt!(astate, pc, stmt)
            if !isempty(astate.changes)
                excstate_excbb = apply_changes!(astate, pc)
                empty!(astate.changes)
                if excstate_excbb !== nothing
                    # propagate the escape information of this block to the exception handler block
                    excstate, excbb = excstate_excbb
                    if propagate_bbstate!(astate, excstate, excbb)::Bool
                        push!(W, excbb)
                    end
                end
            else
                # propagate the escape information of this block to the exception handler block
                # even if there are no changes made on this statement
                if !is_nothrow(ir, pc)
                    curr_hand = get_catch_handler(astate, pc)
                    if curr_hand !== nothing
                        enter_node = ir[SSAValue(curr_hand.enter_idx)][:stmt]::EnterNode
                        if propagate_bbstate!(astate, currstate, enter_node.catch_dest)::Bool
                            push!(W, enter_node.catch_dest)
                        end
                    end
                end
            end

            if new_nodes_counter > 0
                @assert @isdefined(attach_before_idxs) && @isdefined(attach_after_idxs) && @isdefined(nb) && @isdefined(n_nodes)
                @goto analyze_new_node
            end
        end

        begin @label fall_through
            nextbb = currbb + 1
        end

        begin @label propagate_state
            ret = propagate_bbstate!(astate, currstate, nextbb, #=allow_direct_propagation=#!(@isdefined nextcurrbb))
            if ret === nothing
                @assert currbb == only(bbs[nextbb].preds)
                nextcurrbb = nextbb
            elseif ret
                push!(W, nextbb)
            end
        end

        begin @label next_bb
            if !(@isdefined nextcurrbb)
                nextcurrbb = _bits_findnext(W.bits, 1)
                nextcurrbb == -1 && break # the working set is empty
                delete!(W, nextcurrbb)
                nextcurrstate = astate.bbescapes[nextcurrbb]
                if nextcurrstate isa Bool
                    @assert nextcurrstate === false
                    currstate.escapes = nothing
                else
                    currstate.escapes = nextcurrstate.escapes
                end
            else
                # propagate the current state to the next block directly
            end
            currbb = nextcurrbb
        end
    end

    return EscapeResult(astate)
end

# An absent entry is a singleton. An incoming parent link at that index
# proves the partition grows, regardless of the chosen representatives.
function has_fresh_link(old::EscapeTable, src::EscapeTable)
    @nospecialize old src
    (src === nothing || src === old) && return false
    src isa EscapeNode || return old === nothing && src isa Int
    prev = old === nothing ? EMPTY_NODE : (old::EscapeNode)
    return has_fresh_link(prev.a, src.a) || has_fresh_link(prev.b, src.b) ||
           has_fresh_link(prev.c, src.c) || has_fresh_link(prev.d, src.d)
end

function propagate_bbstate!(astate::AnalysisState, currstate::BlockEscapeState, nextbbidx::Int,
                            allow_direct_propagation::Bool=false)
    bbescapes = astate.bbescapes
    nextstate = bbescapes[nextbbidx]
    if nextstate isa Bool
        nextbb = astate.ir.cfg.blocks[nextbbidx]
        if allow_direct_propagation && length(nextbb.stmts) == 1 && length(nextbb.preds) == 1
            # Performance optimization:
            # If the next block has a single predecessor (the current block) and it has a
            # single statament which is a non-returning terminator, then it can simply
            # propagate the current state to the subsequent block(s). This is valid because
            # it does not update the escape information at all, and even if the state is
            # updated during the further iterations of abstract interpretation, the updated
            # state is always propagated from the predecessor.
            # In such cases, set `bbescapes[nextbbidx] = true` to explicitly indicate that
            # the state for this next block is identical to the state of the predecessor,
            # avoiding unnecessary copying of the state.
            nextpc = only(nextbb.stmts)
            new_nodes_map = astate.new_nodes_map
            if new_nodes_map === nothing || !haskey(new_nodes_map, nextpc)
                nextstmt = astate.ir[SSAValue(nextpc)][:stmt]
                if is_stmt_escape_free(nextstmt)
                    bbescapes[nextbbidx] = true
                    return nothing
                end
            end
        end
        bbescapes[nextbbidx] = copy(currstate)
        return true
    else
        # On a single-predecessor revisit, start from the newer snapshot
        # to reuse its paths. Only reverse the join when we already know
        # the destination changes, since the merge then reports changes
        # relative to the incoming state instead of the old destination.
        if length(astate.ir.cfg.blocks[nextbbidx].preds) == 1 &&
                has_fresh_link(nextstate.escapes, currstate.escapes)
            old = nextstate.escapes
            nextstate.escapes = currstate.escapes
            merge_entries!(astate, nextstate, old, currstate.escapes, 0,
                           top_shift(currstate.nargs + currstate.nstmts))
            return true
        end
        return propagate_bbstate!(astate, nextstate, currstate, nextstate.escapes)
    end
end

# NOTE we can't include `ReturnNode` here since it may add `ReturnEscape` change
is_stmt_escape_free(@nospecialize(stmt)) =
    stmt === nothing || stmt isa GotoNode || stmt isa Core.GotoIfNot ||
    stmt isa EnterNode || isexpr(stmt, :leave)

# Only visit the parts of the incoming state that differ from a snapshot
# already included in the destination. Merge links as equivalences, since
# different incoming paths can choose different representatives.
function propagate_bbstate!(astate::AnalysisState, dest::BlockEscapeState, src::BlockEscapeState,
                            previous::EscapeTable)
    return merge_entries!(astate, dest, src.escapes, previous, 0, top_shift(src.nargs + src.nstmts))
end
function merge_entries!(astate::AnalysisState, dest::BlockEscapeState, node::EscapeTable,
                        previous::EscapeTable, lo::Int, shift::Int)
    # Keep a single calling convention across node and leaf types.
    @nospecialize node previous
    (node === nothing || node === previous) && return false
    if node isa EscapeNode
        old = previous === nothing ? EMPTY_NODE : (previous::EscapeNode)
        changed = false
        if node.a !== nothing && node.a !== old.a
            changed |= merge_entries!(astate, dest, node.a, old.a, lo, shift-2)
        end
        if node.b !== nothing && node.b !== old.b
            changed |= merge_entries!(astate, dest, node.b, old.b, lo | (1 << shift), shift-2)
        end
        if node.c !== nothing && node.c !== old.c
            changed |= merge_entries!(astate, dest, node.c, old.c, lo | (2 << shift), shift-2)
        end
        if node.d !== nothing && node.d !== old.d
            changed |= merge_entries!(astate, dest, node.d, old.d, lo | (3 << shift), shift-2)
        end
        return changed
    elseif node isa Int
        return merge_alias!(astate, dest, lo, node)
    else
        old, incoming = dest[lo], (node::EscapeRoot).info
        if incoming ⊑ₑ old
            # Even if the object itself cannot widen, this edge can bring
            # new fields into a group whose contents are already unknown.
            if old.ObjectInfo === ⊤ₒ && incoming.ObjectInfo isa HasIndexableFields
                before = dest.escapes
                merge_unknown_fields!(astate, dest, lo, incoming.ObjectInfo)
                return dest.escapes !== before
            end
            return false
        end
        joined = join_escapes(old, incoming)
        dest[lo] = joined
        if joined.ObjectInfo === ⊤ₒ
            merge_unknown_fields!(astate, dest, lo, old.ObjectInfo)
            merge_unknown_fields!(astate, dest, lo, incoming.ObjectInfo)
        end
        return true
    end
end

# Apply
# =====
# Apply `Change`s and update the current escape information `currstate`

struct AllEscapeChange <: Change
    xidx::Int
end
struct ReturnEscapeChange <: Change
    xidx::Int
end
struct ThrownEscapeChange <: Change
    xidx::Int
end
struct ObjectInfoChange <: Change
    xidx::Int
    ObjectInfo::ObjectInfo
end
struct LivenessChange <: Change
    xidx::Int
end
struct AliasChange <: Change
    xidx::Int
    yidx::Int
end

# Pending nodes have their own SSA indices, but share their insertion point's
# handler stack. A scoped value can introduce an EnterNode without a catch.
function get_catch_handler(astate::AnalysisState, pc::Int)
    (; ir, handler_info) = astate
    handler_info === nothing && return nothing
    if pc > length(ir.stmts)
        pc = ir.new_nodes.info[pc - length(ir.stmts)].pos
    end
    while (handler = gethandler(handler_info, pc)) !== nothing
        pc = handler.enter_idx
        enter = ir[SSAValue(pc)][:stmt]::EnterNode
        enter.catch_dest != 0 && return handler
    end
    return nothing
end

# Apply changes to the current alias roots and return the exception
# handler's state if the current statement is inside a `try` block.
function apply_changes!(astate::AnalysisState, pc::Int)
    nothrow = is_nothrow(astate.ir, pc)
    curr_hand = get_catch_handler(astate, pc)
    for change in astate.changes
        if change isa AllEscapeChange
            apply_all_escape_change!(astate, change)
        elseif change isa ReturnEscapeChange
            apply_return_escape_change!(astate, change)
        elseif change isa ThrownEscapeChange
            @assert !nothrow "ThrownEscapeChange in a nothrow statement"
            if curr_hand !== nothing
                # If there is a handler for this statement, escape information needs to be
                # propagated to the exception handler block via `propagate_exct_state!`
                # after all alias information has been updated.
                # Note that it is not necessary to update the `ThrownEscape` information for
                # this current block for this case. This is because if an object is raised,
                # the control flow will transition to the exception handler block. Otherwise,
                # no exception is raised, thus the `ThrownEscape` information for this
                # statement does not need to be propagated to subsequent statements.
                continue
            else
                apply_thrown_escape_change!(astate, change)
            end
        elseif change isa ObjectInfoChange
            apply_object_info_change!(astate, change)
        elseif change isa LivenessChange
            apply_liveness_change!(astate, change, pc)
        else
            apply_alias_change!(astate, change::AliasChange)
        end
    end
    if !nothrow && curr_hand !== nothing
        return make_exc_state(astate, curr_hand.enter_idx)
    else
        return nothing
    end
end

# When this statement is inside a `try` block with an associated exception handler,
# escape information needs to be propagated to the `catch` block of the exception handler.
# Additionally, the escape information needs to be updated to reflect the possibility that
# objects raised as the exception might be `catch`ed.
# In the current Julia implementation, mechanisms like `rethrow()` or `Expr(:the_exception)`
# allow access to the exception object from anywhere. Consequently, any objects that might
# be raised as exceptions must be assigned the most conservative escape information.
# As a potential future improvement, if effect analysis or similar techniques can guarantee
# that no function calls capable of returning exception objects
# (e.g., `Base.current_exceptions()`) exist within the `catch` block, we could avoid
# propagating the most conservative escape information. Instead, alias information could be
# added between all objects that might be raised as exceptions and the `:the_exception` of
# the `catch` block.
function make_exc_state(astate::AnalysisState, enter_idx::Int)
    enter_node = astate.ir[SSAValue(enter_idx)][:stmt]::EnterNode
    excstate = copy(astate.currstate)
    # update escape information of any objects that might be raised as exception:
    # currently their escape information is simply widened to `⊤` (the most conservative information)
    for change in astate.changes
        local xidx::Int
        if change isa ThrownEscapeChange
            xidx = change.xidx
        elseif change isa AllEscapeChange
            xidx = change.xidx
        else
            continue
        end
        escape_all!(astate, excstate, xidx)
    end
    return excstate, enter_node.catch_dest
end

function apply_all_escape_change!(astate::AnalysisState, change::AllEscapeChange)
    (; xidx) = change
    escape_all!(astate, astate.currstate, xidx)
    return nothing
end

# A preceding change at this statement may have introduced new aliases
# since the analysis queued the escape of the object's original fields.
function escape_all!(astate::AnalysisState, state::BlockEscapeState, idx::Int)
    old = state[idx]
    old === ⊤ && return nothing
    state[idx] = ⊤
    merge_unknown_fields!(astate, state, idx, old.ObjectInfo)
    return nothing
end

function apply_return_escape_change!(astate::AnalysisState, change::ReturnEscapeChange)
    (; xidx) = change
    xinfo = astate.currstate[xidx]
    (; ReturnEscape) = xinfo
    if !ReturnEscape
        astate.currstate[xidx] = EscapeInfo(xinfo; ReturnEscape=true)
    end
end

function apply_thrown_escape_change!(astate::AnalysisState, change::ThrownEscapeChange)
    (; xidx) = change
    xinfo = astate.currstate[xidx]
    (; ThrownEscape) = xinfo
    if !ThrownEscape
        astate.currstate[xidx] = EscapeInfo(xinfo; ThrownEscape=true)
    end
end

function apply_object_info_change!(astate::AnalysisState, change::ObjectInfoChange)
    (; xidx, ObjectInfo) = change
    # A loop can revisit a definition after the object escaped on a backedge.
    # A strong field update must not turn an all-escape state into a local object.
    xinfo = astate.currstate[xidx]
    _, entry = escape_root(astate.currstate, xidx)
    aliased = entry !== nothing && entry.rank > 0
    if xinfo === ⊤ || (aliased && xinfo.ObjectInfo === ⊤ₒ)
        merge_unknown_fields!(astate, astate.currstate, xidx, ObjectInfo)
        return nothing
    end
    # A store through a possible alias cannot kill the other members' fields.
    if aliased
        ObjectInfo = xinfo.ObjectInfo ⊔ₒ ObjectInfo
    end
    astate.currstate[xidx] = EscapeInfo(xinfo; ObjectInfo)
    if ObjectInfo === ⊤ₒ
        merge_unknown_fields!(astate, astate.currstate, xidx, xinfo.ObjectInfo)
    end
end

function apply_liveness_change!(astate::AnalysisState, change::LivenessChange, pc::Int)
    (; xidx) = change
    xinfo = astate.currstate[xidx]
    (; Liveness) = xinfo
    if Liveness === ⊤ₗ
        return nothing
    elseif Liveness === ⊥ₗ
        astate.currstate[xidx] = EscapeInfo(xinfo; Liveness=PCLiveness(pc))
    else
        Liveness = Liveness::PCLiveness
        if pc ∈ Liveness.pcs
            return nothing
        end
        pcs = push!(copy(Liveness.pcs), pc)
        astate.currstate[xidx] = EscapeInfo(xinfo; Liveness=PCLiveness(pcs))
    end
end

function apply_alias_change!(astate::AnalysisState, change::AliasChange)
    merge_alias!(astate, astate.currstate, change.xidx, change.yidx)
    return nothing
end

# Facts in snapshots can be shared when a join needs no new storage.
function join_escapes(x::EscapeInfo, y::EscapeInfo)
    (x === y || x === ⊤ || y === ⊥) && return x
    (x === ⊥ || y === ⊤) && return y
    return x ⊔ₑ y
end

function merge_alias!(astate::AnalysisState, state::BlockEscapeState, xidx::Int, yidx::Int)
    xr, x = escape_root(state, xidx)
    yr, y = escape_root(state, yidx)
    xr == yr && return false
    xrank = x === nothing ? 0 : x.rank
    yrank = y === nothing ? 0 : y.rank
    xinfo = x === nothing ? (xr ≤ state.nargs ? ArgEscape() : ⊥) : x.info
    yinfo = y === nothing ? (yr ≤ state.nargs ? ArgEscape() : ⊥) : y.info
    if xrank < yrank
        xr, yr = yr, xr
        xrank, yrank = yrank, xrank
        xinfo, yinfo = yinfo, xinfo
    end
    # Keep a method-wide index of possible aliases for getaliases and
    # isaliased. The flow-sensitive facts belong to this block's forest.
    aliases = astate.aliasset
    a, b = find_alias_root!(aliases, xr), find_alias_root!(aliases, yr)
    a == b || union_alias_roots!(aliases, a, b)
    joined = join_escapes(xinfo, yinfo)
    setentry!(state, yr, xr)
    if xrank == yrank || joined !== xinfo
        rank = xrank == yrank ? xrank + 1 : xrank
        setentry!(state, xr, EscapeRoot(rank, joined))
    end
    if joined.ObjectInfo === ⊤ₒ
        merge_unknown_fields!(astate, state, xr, xinfo.ObjectInfo)
        merge_unknown_fields!(astate, state, xr, yinfo.ObjectInfo)
    end
    return true
end

# Widening a tracked object to unknown contents must not sever the link
# to the values in its fields. Record those aliases after the union, so
# even a cyclic field graph makes progress on each recursive merge.
function merge_unknown_fields!(astate::AnalysisState, state::BlockEscapeState,
                               root::Int, obj::ObjectInfo)
    obj isa HasIndexableFields || return nothing
    for field in obj.fields
        field isa AliasedMemory || continue
        traverse_aliased_memory(field) do @nospecialize val
            if val isa Union{GlobalRef,Core.BindingPartition}
                escape_all!(astate, state, root)
            else
                with_profitable_irval(astate, val) do idx::Int
                    if state[root] === ⊤
                        escape_all!(astate, state, idx)
                    else
                        merge_alias!(astate, state, root, idx)
                    end
                end
            end
        end
    end
    return nothing
end

# Add
# ===
# Store `Change`s for the current escape state that will be applied later

function add_all_escape_change!(astate::AnalysisState, @nospecialize(x))
    @assert isempty(astate.visited)
    _add_all_escape_change!(astate, x)
    empty!(astate.visited)
end
function _add_all_escape_change!(astate::AnalysisState, @nospecialize(x))
    with_profitable_irval(astate, x) do xidx::Int
        __add_all_escape_change!(astate, xidx)
    end
end
function __add_all_escape_change!(astate::AnalysisState, xidx::Int)
    push!(astate.changes, AllEscapeChange(xidx))
    # Propagate the updated information to the field values of `x`
    traverse_object_memory(_add_all_escape_change!, astate, xidx)
end

function add_return_escape_change!(astate::AnalysisState, @nospecialize(x))
    @assert isempty(astate.visited)
    _add_return_escape_change!(astate, x)
    empty!(astate.visited)
end
function _add_return_escape_change!(astate::AnalysisState, @nospecialize(x))
    with_profitable_irval(astate, x) do xidx::Int
        push!(astate.changes, ReturnEscapeChange(xidx))
        push!(astate.changes, LivenessChange(xidx))
        # Propagate the updated information to the field values of `x`
        traverse_object_memory(_add_return_escape_change!, astate, xidx)
    end
end

function add_thrown_escape_change!(astate::AnalysisState, @nospecialize(x))
    @assert isempty(astate.visited)
    _add_thrown_escape_change!(astate, x)
    empty!(astate.visited)
end
function _add_thrown_escape_change!(astate::AnalysisState, @nospecialize(x))
    with_profitable_irval(astate, x) do xidx::Int
        push!(astate.changes, ThrownEscapeChange(xidx))
        # Propagate the updated information to the field values of `x`
        traverse_object_memory(_add_thrown_escape_change!, astate, xidx)
    end
end

function add_object_info_change!(astate::AnalysisState, @nospecialize(x), ObjectInfo::ObjectInfo)
    with_profitable_irval(astate, x) do xidx::Int
        push!(astate.changes, ObjectInfoChange(xidx, ObjectInfo))
    end
    return nothing
end

function add_liveness_change!(astate::AnalysisState, @nospecialize(x))
    @assert isempty(astate.visited)
    _add_liveness_change!(astate, x)
    empty!(astate.visited)
end
function _add_liveness_change!(astate::AnalysisState, @nospecialize(x))
    with_profitable_irval(astate, x) do xidx::Int
        push!(astate.changes, LivenessChange(xidx))
        # Propagate the updated information to the field values of `x`
        traverse_object_memory(_add_liveness_change!, astate, xidx)
    end
end

function with_profitable_irval(callback, astate::AnalysisState, @nospecialize(x))
    xidx = iridx(x, astate.currstate)
    if xidx !== nothing
        if !is_identity_free_argtype(argextype(x, astate.ir))
            callback(xidx)
        end
    end
    nothing
end

function with_profitable_irvals(callback, astate::AnalysisState, @nospecialize(x), @nospecialize(y))
    xidx = iridx(x, astate.currstate)
    yidx = iridx(y, astate.currstate)
    if xidx !== nothing && yidx !== nothing
        if (!is_identity_free_argtype(argextype(x, astate.ir)) &&
            !is_identity_free_argtype(argextype(y, astate.ir)))
            callback(xidx, yidx)
        end
    end
    nothing
end

# Pass the analysis state to the callback explicitly, so the common case
# with no tracked fields does not allocate a closure capturing the state.
function traverse_object_memory(callback, astate::AnalysisState, xidx::Int,
                                track_visited::Bool=true)
    (; ObjectInfo) = astate.currstate[xidx]
    if ObjectInfo isa HasIndexableFields && (!track_visited || xidx ∉ astate.visited)
        track_visited && push!(astate.visited, xidx) # avoid infinite traversal for cyclic references
        for xfinfo in ObjectInfo.fields
            if xfinfo isa AliasedMemory
                traverse_aliased_memory(xfinfo) do @nospecialize aval
                    callback(astate, aval)
                end
            end
        end
    end
end

function traverse_aliased_memory(callback, MemoryInfo::AliasedMemory)
    alias = MemoryInfo.alias
    if alias isa AliasedValues
        for aval in alias
            callback(aval)
        end
    else
        callback(alias)
    end
end

function add_alias_change!(astate::AnalysisState, @nospecialize(x), @nospecialize(y))
    @assert isempty(astate.visited) "non-empty visited set"
    if isa(x, Union{GlobalRef,Core.BindingPartition})
        _add_all_escape_change!(astate, y)
    elseif isa(y, Union{GlobalRef,Core.BindingPartition})
        _add_all_escape_change!(astate, x)
    else
        with_profitable_irvals(astate, x, y) do xidx::Int, yidx::Int
            if !isaliased(astate, xidx, yidx)
                push!(astate.changes, AliasChange(xidx, yidx))
            end
        end
    end
    empty!(astate.visited)
    return nothing
end

function _add_alias_change!(astate::AnalysisState, xidx::Int, @nospecialize(y))
    if isa(y, Union{GlobalRef,Core.BindingPartition})
        return __add_all_escape_change!(astate, xidx)
    end
    with_profitable_irval(astate, y) do yidx::Int
        if !isaliased(astate, xidx, yidx)
            push!(astate.changes, AliasChange(xidx, yidx))
        end
    end
    return nothing
end

function add_liveness_changes!(astate::AnalysisState, args::Vector{Any},
                               first_idx::Int = 1, last_idx::Int = length(args))
    for i in first_idx:last_idx
        arg = args[i]
        add_liveness_change!(astate, arg)
    end
end

function add_fallback_changes!(astate::AnalysisState, args::Vector{Any},
                               first_idx::Int = 1, last_idx::Int = length(args))
    for i in first_idx:last_idx
        arg = args[i]
        add_thrown_escape_change!(astate, arg)
        add_liveness_change!(astate, arg)
    end
end

function add_conservative_changes!(astate::AnalysisState, pc::Int, args::Vector{Any},
                                   first_idx::Int = 1, last_idx::Int = length(args))
    for i in first_idx:last_idx
        add_all_escape_change!(astate, args[i])
    end
    add_all_escape_change!(astate, SSAValue(pc)) # it may return GlobalRef etc.
    return nothing
end

# Analyze
# =======
# Subroutines to analyze the current statement and add `Change`s from it

function analyze_stmt!(astate::AnalysisState, pc::Int, @nospecialize(stmt))
    @assert isempty(astate.changes) "`astate.changes` should have been applied"
    if isa(stmt, Expr)
        head = stmt.head
        if head === :call
            analyze_call!(astate, pc, stmt.args)
        elseif head === :invoke
            analyze_invoke!(astate, pc, stmt.args)
        elseif head === :new || head === :splatnew
            analyze_new!(astate, pc, stmt.args)
        elseif head === :foreigncall
            analyze_foreigncall!(astate, pc, stmt.args)
        elseif head === :foreignglobal
            analyze_foreignglobal!(astate, pc, stmt.args)
        elseif is_meta_expr_head(head)
            # meta expressions doesn't account for any usages
        elseif head === :the_exception || head === :static_parameter || head === :copyast
            add_all_escape_change!(astate, SSAValue(pc))
        elseif head === :pop_exception || head === :gc_preserve_begin
            # GC preserve is handled at the end of the region.
        elseif head === :gc_preserve_end
            analyze_gc_preserve!(astate, pc, stmt.args)
        elseif head === :isdefined ||         # returns `Bool`, nothing accounts for any escapes
               head === :throw_undef_if_not   # may throwx `UndefVarError`, nothing accounts for any escapes
        else
            @assert head !== :leave "Found unexpected IR element"
            add_conservative_changes!(astate, pc, stmt.args)
        end
    elseif isa(stmt, PhiNode)
        analyze_edges!(astate, pc, stmt.values)
    elseif isa(stmt, PiNode)
        if isdefined(stmt, :val)
            add_choice_edge!(astate, SSAValue(pc), stmt.val)
        end
    elseif isa(stmt, PhiCNode)
        analyze_edges!(astate, pc, stmt.values)
    elseif isa(stmt, UpsilonNode)
        if isdefined(stmt, :val)
            add_choice_edge!(astate, SSAValue(pc), stmt.val)
        end
    elseif isa(stmt, AnalyzableIRElement)
        add_choice_edge!(astate, SSAValue(pc), stmt)
    else
        @assert !isterminator(stmt) "Found unexpected IR element"
        # A literal or global load may itself be named by an SSA value.
        add_all_escape_change!(astate, SSAValue(pc))
    end
end

# Every possible value of a result must contribute to its field facts. Skipping
# an input without an alias ID would leave the other inputs as the only possible
# sources of a subsequent load. Keep processing tracked aliases even after widening.
function add_choice_edge!(astate::AnalysisState, ret::SSAValue, @nospecialize(val))
    if val isa Union{GlobalRef,Core.BindingPartition}
        add_all_escape_change!(astate, ret)
    elseif is_identity_free_argtype(argextype(val, astate.ir))
        # The value cannot expose mutable aliases, but its fields may differ.
        add_object_info_change!(astate, ret, ⊤ₒ)
    elseif val isa AnalyzableIRElement
        add_alias_change!(astate, ret, val)
    else
        # An embedded object or one of its children can be externally reachable.
        add_all_escape_change!(astate, ret)
    end
    return nothing
end

function analyze_edges!(astate::AnalysisState, pc::Int, edges::Vector{Any})
    ret = SSAValue(pc)
    for i in 1:length(edges)
        if isassigned(edges, i)
            v = edges[i]
            add_choice_edge!(astate, ret, v)
        end
    end
end

struct ArgEscapeInfo
    escape_bits::UInt8
end
function ArgEscapeInfo(x::EscapeInfo)
    has_all_escape(x) && return ArgEscapeInfo(ARG_ALL_ESCAPE)
    escape_bits = 0x00
    has_return_escape(x) && (escape_bits |= ARG_RETURN_ESCAPE)
    has_thrown_escape(x) && (escape_bits |= ARG_THROWN_ESCAPE)
    return ArgEscapeInfo(escape_bits)
end

const ARG_ALL_ESCAPE    = 0x01 << 0
const ARG_RETURN_ESCAPE = 0x01 << 1
const ARG_THROWN_ESCAPE = 0x01 << 2

has_no_escape(x::ArgEscapeInfo)     = !has_all_escape(x) && !has_return_escape(x) && !has_thrown_escape(x)
has_all_escape(x::ArgEscapeInfo)    = x.escape_bits & ARG_ALL_ESCAPE    ≠ 0
has_return_escape(x::ArgEscapeInfo) = x.escape_bits & ARG_RETURN_ESCAPE ≠ 0
has_thrown_escape(x::ArgEscapeInfo) = x.escape_bits & ARG_THROWN_ESCAPE ≠ 0

struct ArgAlias
    aidx::Int
    bidx::Int
end
struct ArgEscapeCache
    argescapes::Vector{ArgEscapeInfo}
    argaliases::Vector{ArgAlias}
    retescape::ArgEscapeInfo
    function ArgEscapeCache(eresult::EscapeResult)
        nargs = eresult.retescape.nargs
        argescapes = Vector{ArgEscapeInfo}(undef, nargs)
        argaliases = ArgAlias[]
        for i = 1:nargs
            arginfo = eresult[i]
            @assert arginfo.ObjectInfo === UnknownMemoryContents() "Argument's memory information isn't tracked"
            argescapes[i] = ArgEscapeInfo(arginfo)
            for j = (i+1):nargs
                if isaliased(eresult, i, j)
                    push!(argaliases, ArgAlias(i, j))
                end
            end
        end
        retescape = ArgEscapeInfo(eresult[0])
        return new(argescapes, argaliases, retescape)
    end
end

# analyze statically-resolved call, i.e. `Expr(:invoke, ::MethodInstance, ...)`
function analyze_invoke!(astate::AnalysisState, pc::Int, args::Vector{Any})
    codeinst = first(args)
    if codeinst isa MethodInstance
        mi = codeinst
    else
        mi = (codeinst::CodeInstance).def
    end
    first_idx, last_idx = 2, length(args)
    add_liveness_changes!(astate, args, first_idx, last_idx)
    # TODO inspect `astate.ir.stmts[pc][:info]` and use const-prop'ed `InferenceResult` if available
    cache = astate.get_escape_cache(codeinst)
    retval = SSAValue(pc)
    if cache isa Bool
        if cache
            # This method call is very simple and has good effects, so there's no need to
            # escape its arguments. However, since the arguments might be returned, we need
            # to consider the possibility of aliasing between them and the return value.
            for argidx = first_idx:last_idx
                arg = args[argidx]
                argt = argextype(arg, astate.ir)
                # A type used as a constructor does not expose an instance.
                argidx == first_idx && argt isa Const && argt.val isa Type && continue
                is_identity_free_argtype(argt) && continue
                add_choice_edge!(astate, retval, arg)
            end
            # The effects do not guarantee that the result is one of the arguments.
            # The callee could also return a fresh object with different fields.
            add_object_info_change!(astate, retval, ⊤ₒ)
            return nothing
        else
            return add_conservative_changes!(astate, pc, args, 2)
        end
    end
    cache = cache::ArgEscapeCache
    method = mi.def::Method
    nargs = Int(method.nargs)
    for (i, argidx) in enumerate(first_idx:last_idx)
        arg = args[argidx]
        if i > nargs
            # handle isva signature
            # COMBAK will this be invalid once we take alias information into account?
            i = nargs
        end
        from_interprocedural!(astate, retval, arg, cache.argescapes[i])
        continue
    end
    for (; aidx, bidx) in cache.argaliases
        add_alias_change!(astate, args[aidx+(first_idx-1)], args[bidx+(first_idx-1)])
    end
    # propagate the escape information of the return value to the `retval::SSAValue`
    from_interprocedural!(astate, retval, retval, cache.retescape)
end

"""
    from_interprocedural!(argescape::ArgEscapeInfo, pc::Int) -> x::EscapeInfo

Reinterprets the escape information imposed on the call argument which is cached as `argescape`
in the context of the caller frame, where `pc` is the SSA statement number of the return value.
"""
function from_interprocedural!(astate::AnalysisState, retval::SSAValue, @nospecialize(arg),
                               argescape::ArgEscapeInfo)
    @assert isempty(astate.visited)
    _from_interprocedural!(astate, retval, arg, argescape)
    empty!(astate.visited)
end
function _from_interprocedural!(astate::AnalysisState, retval::SSAValue, @nospecialize(arg),
                                argescape::ArgEscapeInfo)
    with_profitable_irval(astate, arg) do argidx::Int
        if has_all_escape(argescape)
            push!(astate.changes, AllEscapeChange(argidx))
        else
            if !is_nothrow(astate.ir, retval) && has_thrown_escape(argescape)
                push!(astate.changes, ThrownEscapeChange(argidx))
            end
            if has_return_escape(argescape)
                _add_alias_change!(astate, argidx, retval)
            end
            push!(astate.changes, ObjectInfoChange(argidx, UnknownMemoryContents()))
            push!(astate.changes, LivenessChange(argidx))
        end
        # Propagate the updated information to the field values of `x`
        traverse_object_memory(astate, argidx) do state, @nospecialize(aval)
            _from_interprocedural!(state, retval, aval, argescape)
        end
    end
end

# the only possible 'escape' here is really just that it can return a
# bitcast of its one (pointer) argument, but be conservative anyway
function analyze_foreignglobal!(astate::AnalysisState, pc::Int, args::Vector{Any})
    nargs = length(args)
    if !(1 ≤ nargs ≤ 2) # (target[, id])
        # invalid foreignglobal, no escape
        return
    end
    name = args[1]
    nothrow = is_nothrow(astate.ir, pc)
    if !isexpr(name, :tuple)
        nothrow || add_thrown_escape_change!(astate, name)
        add_liveness_change!(astate, name)
    end
end

# analyze every argument `(args[6:5+length(args[3])])` and the name `args[1]`
# TODO: we can apply a similar strategy like builtin calls to specialize some foreigncalls
function analyze_foreigncall!(astate::AnalysisState, pc::Int, args::Vector{Any})
    nargs = length(args)
    if nargs < 6
        # invalid foreigncall, just escape everything
        add_conservative_changes!(astate, pc, args)
        return
    end
    # A foreign call may return a reference to externally accessible storage.
    add_all_escape_change!(astate, SSAValue(pc))
    argtypes = args[3]::SimpleVector
    nargs = length(argtypes)
    name = args[1]
    # NOTE array allocations might have been proven as nothrow (https://github.com/JuliaLang/julia/pull/43565)
    nothrow = is_nothrow(astate.ir, pc)
    if !isexpr(name, :tuple)
        nothrow || add_thrown_escape_change!(astate, name)
        add_liveness_change!(astate, name)
    end
    for i = 1:nargs
        # we should escape this argument if it is directly called,
        # otherwise just impose ThrownEscape if not nothrow
        arg = args[5+i]
        if argtypes[i] === Any
            add_all_escape_change!(astate, arg)
        elseif nothrow
            add_liveness_change!(astate, arg)
        else
            add_thrown_escape_change!(astate, arg)
            add_liveness_change!(astate, arg)
        end
    end
    for i = (5+nargs):length(args)
        arg = args[i]
        add_liveness_change!(astate, arg)
    end
end

function analyze_gc_preserve!(astate::AnalysisState, _pc::Int, args::Vector{Any})
    @assert length(args) == 1 "invalid :gc_preserve_end"
    val = args[1]
    @assert val isa SSAValue "invalid :gc_preserve_end"
    beginstmt = astate.ir[val][:stmt]
    @assert isexpr(beginstmt, :gc_preserve_begin) "invalid :gc_preserve_end"
    beginargs = beginstmt.args
    # COMBAK we might need to add liveness for all statements from `:gc_preserve_begin` to `:gc_preserve_end`
    add_liveness_changes!(astate, beginargs)
end

function analyze_call!(astate::AnalysisState, pc::Int, args::Vector{Any})
    f = Compiler._global_call_singleton(first(args), astate.ir)
    if f isa IntrinsicFunction
        if is_nothrow(astate.ir, pc)
            add_liveness_changes!(astate, args, 2)
        else
            add_fallback_changes!(astate, args, 2)
        end
        # A pointer load may return an object with unknown contents.
        add_all_escape_change!(astate, SSAValue(pc))
    elseif f isa Builtin
        result = analyze_builtin!(f, astate, pc, args)
        if result === missing
            # if this call hasn't been handled by any of pre-defined handlers, escape it conservatively
            add_conservative_changes!(astate, pc, args)
        elseif result === true || is_nothrow(astate.ir, pc)
            add_liveness_changes!(astate, args, 2)
        else
            add_fallback_changes!(astate, args, 2)
        end
    else
        # escape this generic function or unknown function call conservatively
        add_conservative_changes!(astate, pc, args)
    end
end

analyze_builtin!(@nospecialize(_), _...) = missing

# safe builtins
analyze_builtin!(::typeof(isa), _...) = false
analyze_builtin!(::typeof(typeof), _...) = false
analyze_builtin!(::typeof(sizeof), _...) = false
analyze_builtin!(::typeof(===), _...) = false
analyze_builtin!(::typeof(Core.donotdelete), _...) = false
# not really safe, but `ThrownEscape` will be imposed later
analyze_builtin!(::typeof(throw), _...) = false
analyze_builtin!(::typeof(Core.throw_methoderror), _...) = false

function analyze_builtin!(::typeof(ifelse), astate::AnalysisState, pc::Int, args::Vector{Any})
    length(args) == 4 || return false
    _, cond, th, el = args
    ret = SSAValue(pc)
    condt = argextype(cond, astate.ir)
    if isa(condt, Const) && (cond = condt.val; isa(cond, Bool))
        add_choice_edge!(astate, ret, cond ? th : el)
    else
        add_choice_edge!(astate, ret, th)
        add_choice_edge!(astate, ret, el)
    end
    return false
end

function analyze_builtin!(::typeof(typeassert), astate::AnalysisState, pc::Int, args::Vector{Any})
    length(args) == 3 || return false
    _, obj, _ = args
    add_choice_edge!(astate, SSAValue(pc), obj)
    return false
end

function analyze_new!(astate::AnalysisState, pc::Int, args::Vector{Any}, add_liveness::Bool=true)
    obj = SSAValue(pc)
    nargs = length(args)
    typ = widenconst(argextype(obj, astate.ir))
    nflds = fieldcount_noerror(typ)
    if nflds === nothing
        # The values stored into the fields can't be analyzed precisely:
        # Alias `obj` with its field values so that escape information for `obj` is directly
        # propagated to the field values.
        for i in 2:nargs
            arg = args[i]
            add_alias_change!(astate, obj, arg)
            add_liveness && add_liveness_change!(astate, arg)
        end
        add_object_info_change!(astate, obj, ⊤ₒ)
    else
        fields = Vector{MemoryInfo}(undef, nflds)
        for i = 1:nflds
            if i+1 > nargs
                xfinfo = UninitializedMemory()
            else
                arg = args[i+1]
                xfinfo = AliasedMemory(arg, false)
                add_liveness && add_liveness_change!(astate, arg)
            end
            fields[i] = xfinfo
        end
        add_object_info_change!(astate, obj, HasIndexableFields(fields))
    end
    if !is_nothrow(astate.ir, pc)
        add_thrown_escape_change!(astate, obj)
    end
end

function analyze_builtin!(::typeof(tuple), astate::AnalysisState, pc::Int, args::Vector{Any})
    # `add_liveness = false` since it will be added in `escape_call!` instead
    analyze_new!(astate, pc, args, #=add_liveness=#false)
    return true # `tuple` call is always no throw
end

function analyze_builtin!(::typeof(isdefined), astate::AnalysisState, pc::Int, args::Vector{Any})
    length(args) ≥ 3 || return false
    ir = astate.ir
    obj = args[2]
    if isa(obj, SSAValue) || isa(obj, Argument)
        objinfo = astate.currstate[obj]
    else
        return false
    end
    # A backedge can invalidate a previously constant result. Recompute
    # it from the merged state, including when field information was lost.
    delete!(astate.ssamemoryinfo, pc)
    ObjectInfo = objinfo.ObjectInfo
    ObjectInfo isa HasIndexableFields || return false
    fval = try_compute_field(ir, args[3])
    fval === nothing && return false
    typ = widenconst(argextype(obj, ir))
    fidx = try_compute_fieldidx(typ, fval)
    fidx === nothing && return false
    # A refined receiver can have more fields than the alternatives seen so far.
    fidx > length(ObjectInfo.fields) && return false
    xfinfo = ObjectInfo.fields[fidx]
    if xfinfo isa UninitializedMemory
        astate.ssamemoryinfo[pc] = false
    else
        xfinfo = xfinfo::AliasedMemory
        if !xfinfo.maybeundef
            astate.ssamemoryinfo[pc] = true
        end
    end
    return false
end

function analyze_builtin!(::typeof(getfield), astate::AnalysisState, pc::Int, args::Vector{Any})
    length(args) ≥ 3 || return false
    ir, bbstate = astate.ir, astate.currstate
    obj = args[2]
    typ = widenconst(argextype(obj, ir))
    retval = SSAValue(pc)
    if hasintersect(typ, Module) # global load
        @goto unanalyzable_object
    elseif isa(obj, SSAValue) || isa(obj, Argument)
        objinfo = bbstate[obj]
    else
        @label unanalyzable_object
        add_all_escape_change!(astate, obj)
        add_all_escape_change!(astate, retval)
        return false
    end
    nothrow = is_nothrow(astate.ir, pc)
    ObjectInfo = objinfo.ObjectInfo
    if ObjectInfo isa HasIndexableFields
        fval = try_compute_field(ir, args[3])
        fval === nothing && @goto conservative_propagation
        fidx = try_compute_fieldidx(typ, fval)
        fidx === nothing && @goto conservative_propagation
        fidx > length(ObjectInfo.fields) && @goto conservative_propagation
        xfinfo = ObjectInfo.fields[fidx]
        if xfinfo isa UninitializedMemory
            # `UndefRefError` should be raised here
            astate.ssamemoryinfo[pc] = UninitializedMemory() # TODO CFG-aware load-forwarding facts
        else
            xfinfo::AliasedMemory
            nothrow |= !xfinfo.maybeundef # refine `nothrow` information if possible
            traverse_aliased_memory(xfinfo) do @nospecialize aval
                # Reuse the captured pc instead of boxing the local retval.
                add_choice_edge!(astate, SSAValue(pc), aval)
                if xfinfo.maybeundef || get(astate.ssamemoryinfo, pc, aval) !== aval
                    astate.ssamemoryinfo[pc] = ConflictedMemory() # TODO CFG-aware load-forwarding facts
                else
                    astate.ssamemoryinfo[pc] = aval
                end
            end
        end
    else
        @label conservative_propagation
        # the field being read couldn't be analyzed precisely, now we need to:
        # 1. mark its `ObjectInfo` as `UnknownMemoryContents`, and also
        # 2. alias the object to the returned value (since the field may opoint to `obj` itself)
        add_object_info_change!(astate, obj, ⊤ₒ)     # 1
        add_alias_change!(astate, obj, retval)       # 2
        add_all_escape_change!(astate, retval)
        astate.ssamemoryinfo[pc] = UnknownMemory()
    end
    return nothrow
end

function analyze_builtin!(::typeof(setfield!), astate::AnalysisState, pc::Int, args::Vector{Any})
    length(args) ≥ 4 || return false
    ir, bbstate = astate.ir, astate.currstate
    obj = args[2]
    typ = widenconst(argextype(obj, ir))
    val = args[4]
    objinfo = obj isa AnalyzableIRElement ? bbstate[obj] : nothing
    if hasintersect(typ, Module) || objinfo === nothing || has_all_escape(objinfo)
        # A store into a global or unanalyzable object escapes even an
        # identity-free value such as a String.
        xidx = iridx(val, bbstate)
        if xidx !== nothing
            __add_all_escape_change!(astate, xidx)
            empty!(astate.visited)
        end
        add_choice_edge!(astate, SSAValue(pc), val)
        return false
    end
    ObjectInfo = objinfo.ObjectInfo
    if ObjectInfo isa HasIndexableFields
        fval = try_compute_field(ir, args[3])
        fval === nothing && @goto conservative_propagation
        fidx = try_compute_fieldidx(typ, fval)
        fidx === nothing && @goto conservative_propagation
        fidx > length(ObjectInfo.fields) && @goto conservative_propagation
        ObjectInfo = copy(ObjectInfo)
        ObjectInfo.fields[fidx] = AliasedMemory(val, false)
        add_object_info_change!(astate, obj, ObjectInfo)
    else
        @label conservative_propagation
        # the field being stored couldn't be analyzed precisely, now we need to:
        # 1. mark its `ObjectInfo` as `UnknownMemoryContents`, and also
        # 2. alias the object to the stored value (since the field may opoint to `obj` itself)
        add_object_info_change!(astate, obj, ⊤ₒ) # 1
        add_alias_change!(astate, obj, val)      # 2
    end
    # also propagate escape information imposed on the return value of this `setfield!`
    add_choice_edge!(astate, SSAValue(pc), val)
    return false
end

function analyze_builtin!(::typeof(Core.finalizer), astate::AnalysisState, _::Int, args::Vector{Any})
    if length(args) ≥ 3
        obj = args[3]
        add_liveness_change!(astate, obj) # TODO setup a proper FinalizerEscape?
    end
    return false
end

end # baremodule EscapeAnalysis
