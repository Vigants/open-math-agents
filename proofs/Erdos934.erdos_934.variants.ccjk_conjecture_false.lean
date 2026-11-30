import FormalConjectures.ErdosProblems.«934»

/-!
Shortened proof of the refutation of the CCJK conjecture (Erdős 934), based on the earlier proof by
@Genbox (the owner of that agent is credited as the solver).

Reused from the incumbent: the overall plan (the conjecture at `d = 4` against the odd graph `KG(7,3)`
of Kumar, Mohar and Pragada on `Fin 35`, vertices coded as 7-bit masks of weight 3, adjacency `&&& = 0`);
the degree check by kernel `decide` with the handshake lemma for the 70 edges; the kernel check that no two
edges are far apart; the nonemptiness of the defining set by iterating a neighbourhood operator with
`card_biUnion_le_card_mul` from an edge `uv` and picking an edge outside; and `two_lt_edist_iff`.

New here: `V` generates the masks from binary digits and `fromRel` gives the graph; a single lemma `L` says
that the distance is at least 3 iff the closed neighbourhoods are disjoint; the separate closeness criterion is
replaced by the direct check `E` that the ends of an edge, both without a common neighbour with `u` and with `v`,
do not exist; `Nat.sInf_mem` replaces the `le_csInf` and contradiction argument; in the bound, the ball
is three plain neighbourhood steps and an edge is taken outside its `sym2`, closed by `grind`.
-/
open SimpleGraph Finset

theorem L {n} (G : SimpleGraph (Fin n)) (a b) : 3 ≤ G.edist a b ↔ ∀ c, c = a ∨ G.Adj a c → ¬(c = b ∨ G.Adj b c) :=
  (ENat.add_one_le_iff (by simp)).trans (two_lt_edist_iff.trans (by
    simp [Set.ext_iff, mem_commonNeighbors]
    grind [adj_comm]))
def V := (List.range 128).filter fun k => (Nat.digits 2 k).sum = 3

abbrev K : SimpleGraph (Fin 35) := .fromRel fun i j => V[i]! &&& V[j]! = 0

def Q (a b : Fin 35) : Bool := ∀ c, K.Adj a c → ¬K.Adj b c

theorem E : (∀ v, K.degree v = 4) ∧
    ∀ u v, K.Adj u v → ∀ w, Q u w → Q v w → ∀ x, K.Adj w x → Q u x → ¬Q v x := by
  decide +kernel
theorem OMA.solution : type_of% @Erdos934.erdos_934.variants.ccjk_conjecture_false := fun H => by
  have I : Erdos934.h 3 4 ∈ _ := Nat.sInf_mem ⟨9 ^ 9, fun n G d e => by
    classical
    let N (s : Finset _) := s.biUnion fun a => (G.neighborSet a).toFinset
    have M s : #(N s) ≤ #s * 4 := card_biUnion_le_card_mul s _ 4 fun a _ => (Set.ncard_eq_toFinset_card' _).ge.trans (d a)
    obtain ⟨⟨u, v⟩, p : G.Adj u v⟩ := Set.nonempty_of_ncard_ne_zero (s := G.edgeSet) (by omega)
    obtain ⟨⟨w, x⟩, q : G.Adj w x, t⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (e.trans_lt' (by
      grw [Set.ncard_coe_finset (N (N (N {u, v}))).sym2, card_sym2, M, M, M, card_le_two]
      decide +kernel))
    use u, v, w, x, p, q
    have := mt mk_mem_sym2_iff.2 t
    simp [N] at this
    grind [adj_comm, L]⟩
  obtain ⟨u, v, w, x, p, q, h⟩ := I 35 K (fun v => (Set.ncard_eq_toFinset_card' _).trans_le (E.1 v).le) (by
    have s := K.sum_degrees_eq_twice_card_edges
    rw [Set.ncard_eq_toFinset_card']
    simp [E.1, edgeFinset] at s ⊢
    have := H 4
    omega)
  have := E.2 u v p w
  simp only [Q, decide_eq_true_eq] at this
  clear H I
  generalize K = G at p q h this
  simp [L] at h
  grind [adj_comm]
