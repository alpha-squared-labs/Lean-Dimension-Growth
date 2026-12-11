/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedLineCyclicTower
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffineLineAdicTrace

/-! A compatible coordinate at each prime power identifies the additive
inverse limit with the p-adic integers and controls every projection. -/
@[expose] public noncomputable section
namespace DimensionGrowth.EndpointOrthogonality
variable (p : ℕ) [Fact p.Prime] (V : ℕ → Type*) [∀ n, AddCommGroup (V n)]
  (r : ∀ n, V (n+1) →+ V n)

def closedLineCyclicLimit : AddSubgroup (∀ n, V n) where
  carrier := {x | ∀ n : ℕ, r n (x (n+1)) = x n}
  zero_mem' := fun _ ↦ map_zero _
  add_mem' := fun ha hb n ↦ (map_add _ _ _).trans (congrArg₂ (·+·) (ha n) (hb n))
  neg_mem' := fun ha n ↦ (map_neg _ _).trans (congrArg Neg.neg (ha n))

variable (e : ∀ n, V n ≃+ ZMod (p^n))
  (step : ∀ n (x : V (n+1)), ZMod.castHom (pow_dvd_pow p n.le_succ) _ (e (n+1) x) = e n (r n x))

omit [Fact p.Prime] in
theorem closedLineCompatibleResidues (s : ∀ n : ℕ, ZMod (p^n))
    (adj : ∀ n, ZMod.castHom (pow_dvd_pow p n.le_succ) _ (s (n+1)) = s n) (i j : ℕ) (le : i ≤ j) :
    ZMod.castHom (pow_dvd_pow p le) _ (s j) = s i := by
  induction le with
  | refl => rw [ZMod.castHom_self]; rfl
  | @step j h ih =>
    calc ZMod.castHom (pow_dvd_pow p (Nat.le_trans h j.le_succ)) _ (s (j+1)) =
          ZMod.castHom (pow_dvd_pow p h) _ (ZMod.castHom (pow_dvd_pow p j.le_succ) _ (s (j+1))) :=
        (DFunLike.congr_fun (ZMod.castHom_comp (pow_dvd_pow p h) (pow_dvd_pow p j.le_succ)) _).symm
      _ = s i := by rw [adj,ih]

/-- A p-adic integer determines a class by its residue in each cyclic coordinate. -/
def closedLineCyclicClasses : ℤ_[p] →+ closedLineCyclicLimit V r where
  toFun a := ⟨fun n ↦ (e n).symm (PadicInt.toZModPow n a),fun n ↦ by
    apply (e n).injective
    dsimp only
    rw [← step,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
    exact DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow n (n+1) n.le_succ) a⟩
  map_zero' := Subtype.ext (funext fun n ↦ by simp)
  map_add' _ _ := Subtype.ext (funext fun n ↦ by simp)

/-- A compatible family of cyclic coordinates gives a coordinate of the entire limit. -/
def closedLineCyclicAdicTrace : closedLineCyclicLimit V r ≃+ ℤ_[p] := by
  refine (AddEquiv.ofBijective (closedLineCyclicClasses p V r e step) ⟨?_,?_⟩).symm
  · intro a b h
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    exact (e n).symm.injective (congrArg (fun x : closedLineCyclicLimit V r ↦ x.val n) h)
  · intro x
    let s n := e n (x.val n)
    obtain ⟨a,ha⟩ := liftCompatibleResidues p s (closedLineCompatibleResidues p s fun n ↦
      (step n _).trans (congrArg (e n) (x.property n)))
    refine ⟨a,Subtype.ext (funext fun n ↦ ?_)⟩
    change (e n).symm (PadicInt.toZModPow n a) = _
    rw [ha]
    exact (e n).symm_apply_apply _

theorem closedLineCyclicAdicTrace_level (x : closedLineCyclicLimit V r) (n : ℕ) :
    PadicInt.toZModPow n (closedLineCyclicAdicTrace p V r e step x) = e n (x.val n) := by
  let t := closedLineCyclicAdicTrace p V r e step
  have h := congrArg (fun y : closedLineCyclicLimit V r ↦ e n (y.val n)) (t.symm_apply_apply x)
  exact ((e n).apply_symm_apply _).symm.trans h

include step in
theorem closedLineCyclicLimit_project_surjective (n : ℕ) :
    Function.Surjective (fun x : closedLineCyclicLimit V r ↦ x.val n) := by
  intro x
  obtain ⟨a,ha⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) n) (e n x)
  exact ⟨closedLineCyclicClasses p V r e step a,(congrArg (e n).symm ha).trans ((e n).symm_apply_apply _)⟩

/-- A levelwise geometric endomorphism with a common integral scalar acts
on the compatible sequences. -/
def closedLineCyclicLimitEnd (q : ℕ) (f : ∀ n, V n →+ V n) (act : ∀ n x, f n x = q • x) :
    closedLineCyclicLimit V r →+ closedLineCyclicLimit V r where
  toFun x := ⟨fun n ↦ f n (x.val n),fun n ↦ by
    change r n (f (n+1) (x.val (n+1))) = f n (x.val n)
    rw [act,act,map_nsmul,x.property]⟩
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add _ _ _)

theorem closedLineCyclicLimitEnd_eq (q : ℕ) (f : ∀ n, V n →+ V n) (act : ∀ n x, f n x = q • x)
    (x : closedLineCyclicLimit V r) : closedLineCyclicLimitEnd V r q f act x = q • x :=
  Subtype.ext (funext fun n ↦ act n (x.val n))

end DimensionGrowth.EndpointOrthogonality
