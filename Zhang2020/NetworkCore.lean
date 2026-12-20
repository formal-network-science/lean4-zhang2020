module

public import Zhang2020.BlockCounts
public import NetworkScience.Multigraph.Blocks
public import NetworkScience.Partition.Basic

/-! # The paper's definitions in the collection's core

The quantities of the paper, defined on adjacency matrices in `Zhang2020/Defs.lean` so that the
Challenge needs nothing but Mathlib, are those of the multigraphs of the collection's root library
`NetworkScience`: for a symmetric matrix with an even diagonal `A`, the multigraph
`Multigraph.ofAdj A` has adjacency matrix `A`, and its degrees, number of edges, block sizes, block
counts and block degrees are the paper's `k_i`, `E`, `n_r`, `e_rs` and `e_r`. -/

@[expose] public section

namespace Zhang2020

open NetworkScience

variable {N B : ℕ}

/-- The multigraph of a symmetric matrix with an even diagonal has that matrix as its adjacency
matrix. -/
theorem adj_ofAdj (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) :
    (Multigraph.ofAdj A).adj = A :=
  Multigraph.adj_ofAdj hA.1 hA.2

/-- `k_i` is the degree of node `i` in the multigraph of `A`. -/
theorem degree_eq_degree_ofAdj (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (i : Fin N) :
    degree A i = (Multigraph.ofAdj A).degree i := by
  simp only [degree, Multigraph.degree, adj_ofAdj A hA]

/-- `E` is the number of edges of the multigraph of `A`. -/
theorem numEdges_eq_numEdges_ofAdj (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) :
    numEdges A = (Multigraph.ofAdj A).numEdges := by
  have h1 := sum_degree_eq_two_mul_numEdges A hA
  have h2 := (Multigraph.ofAdj A).sum_degree
  simp only [← degree_eq_degree_ofAdj A hA] at h2
  omega

/-- `n_r` is the size of block `r`. -/
theorem groupSize_eq_blockSize (b : Fin N → Fin B) (r : Fin B) :
    groupSize b r = blockSize b r :=
  rfl

/-- `e_rs` is the block count of the multigraph of `A`. -/
theorem blockEdges_eq_blockEdges_ofAdj (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A)
    (b : Fin N → Fin B) (r s : Fin B) :
    blockEdges A b r s = (Multigraph.ofAdj A).blockEdges b r s := by
  rw [Multigraph.blockEdges_eq_sum_ite, adj_ofAdj A hA]
  rfl

/-- `e_r` is the block degree of the multigraph of `A`. -/
theorem blockDegree_eq_blockDegree_ofAdj (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A)
    (b : Fin N → Fin B) (r : Fin B) :
    blockDegree A b r = (Multigraph.ofAdj A).blockDegree b r := by
  rw [← sum_blockEdges_eq_blockDegree]
  simp only [Multigraph.blockDegree, blockEdges_eq_blockEdges_ofAdj A hA]

end Zhang2020
