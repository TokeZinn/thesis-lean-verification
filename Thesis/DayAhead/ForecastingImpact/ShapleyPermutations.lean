import Thesis.DayAhead.ForecastingImpact.Shapley
import Mathlib.Data.Fintype.Perm

/-! # The actual predecessor coalitions in permutation attribution

Forecasting chapter, lines 500–513. Each permutation orders all features;
its marginal contributions telescope exactly. The connection between uniform
permutation frequencies and the factorial formula is recorded separately.
-/

noncomputable section
namespace Thesis.DayAhead.ShapleyPermutations

open Finset
open scoped BigOperators

variable {n : ℕ} {H : Type*} [AddCommGroup H]

def stage (π : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  univ.filter fun i => (π i).val < k

def predecessors (π : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun j => π j < π i

theorem stage_zero (π : Equiv.Perm (Fin n)) : stage π 0 = ∅ := by simp [stage]

theorem stage_full (π : Equiv.Perm (Fin n)) : stage π n = univ := by simp [stage]

theorem stage_succ (π : Equiv.Perm (Fin n)) (k : Fin n) :
    stage π (k.val + 1) = insert (π.symm k) (stage π k.val) := by
  ext i
  simp only [stage, mem_filter, mem_univ, true_and, mem_insert]
  rw [← π.apply_eq_iff_eq_symm_apply, ← Fin.val_inj]
  omega

theorem predecessors_eq_stage (π : Equiv.Perm (Fin n)) (i : Fin n) :
    predecessors π i = stage π (π i).val := rfl

def permContribution (V : Finset (Fin n) → H) (π : Equiv.Perm (Fin n)) (i : Fin n) : H :=
  V (insert i (predecessors π i)) - V (predecessors π i)

theorem stage_telescope (V : Finset (Fin n) → H) (π : Equiv.Perm (Fin n)) :
    ∀ m ≤ n, (∑ k ∈ range m, (V (stage π (k + 1)) - V (stage π k))) =
      V (stage π m) - V ∅ := by
  intro m hm
  induction m with
  | zero => simp [stage_zero]
  | succ m ih =>
    rw [sum_range_succ, ih (Nat.le_of_succ_le hm)]
    abel

theorem sum_permContribution (V : Finset (Fin n) → H) (π : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, permContribution V π i) = V univ - V ∅ := by
  rw [← Equiv.sum_comp π.symm]
  have hstep (k : Fin n) : permContribution V π (π.symm k) =
      V (stage π (k.val + 1)) - V (stage π k.val) := by
    simp only [permContribution, predecessors_eq_stage, Equiv.apply_symm_apply, stage_succ]
  simp_rw [hstep]
  rw [Fin.sum_univ_eq_sum_range (fun m => V (stage π (m + 1)) - V (stage π m)) n,
    stage_telescope V π n le_rfl, stage_full]

end Thesis.DayAhead.ShapleyPermutations
