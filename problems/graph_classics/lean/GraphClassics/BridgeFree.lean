import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity

/-!
# 2-edge-connected graphs are the bridgeless graphs

`SimpleGraph.isEdgeConnected_two_iff_forall_not_isBridge`: a graph is 2-edge-connected
(Mathlib's `IsEdgeConnected 2`) exactly when no `e : Sym2 V` is a bridge (Mathlib's `IsBridge`).
Mathlib states this as a TODO above `SimpleGraph.isEdgeConnected_two` in
`Combinatorics/SimpleGraph/Connectivity/EdgeConnectivity.lean`.

Mathlib's `IsBridge s(u, v)` holds whenever `u` and `v` are not reachable from each other, adjacent
or not, so "no bridge" already includes connectivity: no extra hypothesis is needed.
-/

/-- **2-edge-connected iff bridgeless.** A graph is 2-edge-connected exactly when it has no
bridge (in Mathlib's sense, which counts any pair of mutually unreachable vertices as a bridge). -/
theorem SimpleGraph.isEdgeConnected_two_iff_forall_not_isBridge {V : Type*}
    {G : SimpleGraph V} : G.IsEdgeConnected 2 ↔ ∀ e, ¬ G.IsBridge e := by
  refine ⟨fun h e => ?_, fun h u v => G.isEdgeReachable_two.2 fun e => ?_⟩
  · induction e using Sym2.ind with
    | h u v => exact fun hb => hb.not_isEdgeReachable_two (h u v)
  · refine SimpleGraph.Reachable.reachable_deleteEdges_of_not_isBridge (h e) ?_
    by_contra hr
    exact h _ (SimpleGraph.IsBridge.of_not_reachable hr)
