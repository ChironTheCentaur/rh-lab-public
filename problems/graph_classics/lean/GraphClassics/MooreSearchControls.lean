import GraphClassics.MooreSearch22

/-!
# Planted controls for the completion search

The search behind `search22` must be able to find what it looks for. Here the same `search` runs where
completions exist and must report one (return `false`):

* `plant_petersen`: girth `≥ 5` on the Moore number `10`, from the depth-2 tree over its leaves `4, …, 9`
  (the Petersen graph; 77 nodes, the sizing script's 16 labelled completions).
* `plant_girth6`: girth `≥ 6` on `22` vertices from the depth-3 tree plus the first six leaf edges of the first
  completion in search order (listed by `problems/cubic_cages/moore/gen_search_lean.py controls`).

Both are checked by `decide +kernel`; a search that could not find completions would leave them `true` and this
file would not compile.
-/

namespace GraphClassics.MooreSearch

/-- Planted control: the Petersen graph (girth 5, Moore number 10) is found. -/
theorem plant_petersen : search 10 3 (List.range' 4 6) 6 (treeMask 10) = false := by
  decide +kernel

-- girth >= 6 on 22 vertices: the first completion in search order is [(10, 14), (10, 16), (11, 15), (11, 17), (12, 18), (12, 20), (13, 19), (13, 21), (14, 18), (15, 19), (16, 20), (17, 21)].
-- From its first 6 edges the search visits 420 nodes before finding it (from the bare tree, 7434).
/-- Planted control: a cubic graph of girth `≥ 6` on 22 vertices containing the tree and the first six
leaf edges of a known completion is found (the search returns `false`). -/
theorem plant_girth6 : search 22 4 L22 6 (addEdge 22 (addEdge 22 (addEdge 22 (addEdge 22 (addEdge 22 (addEdge 22 M0 10 14) 10 16) 11 15) 11 17) 12 18) 12 20) = false := by
  decide +kernel


end GraphClassics.MooreSearch
