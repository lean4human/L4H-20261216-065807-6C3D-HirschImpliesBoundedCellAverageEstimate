import PermutedArrangement

namespace Arrangement

open Finset Set
open scoped Classical BigOperators

variable {d n : ℕ}

theorem touches_fiber_head {a : Forms605 (d+1) (n+1)} {b : Fin (n+1) → ℝ}
    (hs : simple605 a b) (dn : d+1 ≤ n+1) :
    ((cells605 a b).filter (fun s => (0 : Fin (n+1)) ∈ active a b s)).card ≤
      2*(sliceCells (Fin.tail a) (Fin.tail b) (a 0) (b 0)).card := by
  let U := (cells605 a b).filter (fun s => (0 : Fin (n+1)) ∈ active a b s)
  let V := (Finset.univ : Finset Bool).product (sliceCells (Fin.tail a) (Fin.tail b) (a 0) (b 0))
  have ha : withHead (a 0) (Fin.tail a) = a := by funext i; induction i using Fin.cases <;> rfl
  have hb : headBounds (b 0) (Fin.tail b) = b := by funext i; induction i using Fin.cases <;> rfl
  have h : U.card ≤ V.card := by
    apply Finset.card_le_card_of_injOn (fun s => (s 0, Fin.tail s))
    · intro s hs'
      obtain ⟨hm,ht⟩ := Finset.mem_filter.mp hs'
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_univ _,when_head_touches (a := Fin.tail a) (b := Fin.tail b) (g := a 0)
        (c := b 0) (by rwa [ha,hb]) dn (by rwa [ha,hb]) (by rwa [ha,hb])⟩
    · intro s _ t _ h
      funext i
      induction i using Fin.cases with
      | zero => exact congrArg Prod.fst h
      | succ i => exact congrFun (congrArg Prod.snd h) i
  simpa [V,Finset.card_product] using h

theorem touches_fiber {a : Forms605 (d+1) (n+1)} {b : Fin (n+1) → ℝ}
    (hs : simple605 a b) (dp : 0 < d) (dn : d+1 ≤ n) (i : Fin (n+1)) :
    ((cells605 a b).filter (fun s => i ∈ active a b s)).card ≤ 2*(n-1).choose d := by
  let e := Equiv.swap (0 : Fin (n+1)) i
  let A := permForms a e
  let B := permBounds b e
  let U := (cells605 a b).filter (fun s => i ∈ active a b s)
  let V := (cells605 A B).filter (fun s => (0 : Fin (n+1)) ∈ active A B s)
  have inj : U.card ≤ V.card := by
    apply Finset.card_le_card_of_injOn (fun s => s ∘ e)
    · intro s hs'
      obtain ⟨hc,ht⟩ := Finset.mem_filter.mp hs'
      apply Finset.mem_filter.mpr
      exact ⟨perm_cell e hc,perm_active e (by simpa [e] using ht)⟩
    · intro s _ t _ eq
      funext j
      obtain ⟨k,rfl⟩ := e.surjective j
      exact congrFun eq k
  have bound := touches_fiber_head (perm_simple hs e) (a := A) (b := B) (by omega)
  let g := A 0
  let c := B 0
  let atail := Fin.tail A
  let btail := Fin.tail B
  have ha : withHead g atail = A := by funext i; induction i using Fin.cases <;> rfl
  have hb : headBounds c btail = B := by funext i; induction i using Fin.cases <;> rfl
  have simp' : simple605 (withHead g atail) (headBounds c btail) := by
    rw [ha,hb]
    exact perm_simple hs e
  have gn : g ≠ 0 := simp'.1 0
  obtain ⟨p,hp⟩ := anchor_exists g gn c
  change V.card ≤ 2*(sliceCells atail btail g c).card at bound
  rw [slice_eq_section gn hp,table_count n d (by omega) (by omega) _ _
    (simple_section gn hp simp' dp (by omega))] at bound
  exact inj.trans bound

end Arrangement
