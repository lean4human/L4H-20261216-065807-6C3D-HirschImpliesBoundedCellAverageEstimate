import FacetIncidence

namespace Arrangement

open Set Finset
open scoped Classical BigOperators

theorem touches_fiber_all {a : Forms605 (d+1) (n+1)} {b : Fin (n+1) → ℝ}
    (hs : simple605 a b) (dn : d+1 ≤ n) (i : Fin (n+1)) :
    ((cells605 a b).filter (fun s => i ∈ active a b s)).card ≤ 2*(n-1).choose d := by
  by_cases dp : 0 < d
  · exact touches_fiber hs dp dn i
  obtain rfl : d = 0 := by omega
  let e := Equiv.swap (0 : Fin (n+1)) i
  let A := permForms a e
  let B := permBounds b e
  let U := (cells605 a b).filter (fun s => i ∈ active a b s)
  let V := (cells605 A B).filter (fun s => (0 : Fin (n+1)) ∈ active A B s)
  have inj : U.card ≤ V.card := by
    apply Finset.card_le_card_of_injOn (fun s => s ∘ e)
    · intro s hs'
      obtain ⟨hc,ht⟩ := Finset.mem_filter.mp hs'
      exact Finset.mem_filter.mpr ⟨perm_cell e hc,perm_active e (by simpa [e] using ht)⟩
    · intro s _ t _ eq
      funext j
      obtain ⟨k,rfl⟩ := e.surjective j
      exact congrFun eq k
  have bound := touches_fiber_head (perm_simple hs e) (a := A) (b := B) (by omega)
  have ha : withHead (A 0) (Fin.tail A) = A := by funext i; induction i using Fin.cases <;> rfl
  have hb : headBounds (B 0) (Fin.tail B) = B := by funext i; induction i using Fin.cases <;> rfl
  have ss : simple605 (withHead (A 0) (Fin.tail A)) (headBounds (B 0) (Fin.tail B)) := by
    rw [ha,hb]
    exact perm_simple hs e
  rw [section_one_count ss] at bound
  exact inj.trans (by simpa using bound)

theorem facet_incidence_sum {a : Forms605 (d+1) (n+1)} {b : Fin (n+1) → ℝ}
    (hs : simple605 a b) (dn : d+1 ≤ n) :
    (∑ s ∈ cells605 a b, (active a b s).card) ≤ (n+1)*(2*(n-1).choose d) := by
  have exchange :
      (∑ s ∈ cells605 a b, (active a b s).card) =
        ∑ i : Fin (n+1), ((cells605 a b).filter fun s => i ∈ active a b s).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.card_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [exchange]
  calc
    _ ≤ ∑ _ : Fin (n+1), 2*(n-1).choose d :=
      Finset.sum_le_sum (fun i _ => touches_fiber_all hs dn i)
    _ = _ := by simp

end Arrangement
