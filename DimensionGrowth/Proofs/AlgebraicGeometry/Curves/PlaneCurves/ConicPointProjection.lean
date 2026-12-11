/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ProjectionHeights
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! Transferring the bounded point count through one of the projections
of the conic projection estimate. The height enlargement is chosen for the whole list. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K]

theorem finiteIntMaps_height_bound {n m : ℕ} [Nonempty (Fin n)]
    (maps : Finset (Matrix (Fin m) (Fin n) ℤ)) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ A ∈ maps, ∀ x : Vec K n, Height.mulHeight (intMap A x) ≤ D*Height.mulHeight x := by
  classical
  let value (A : Matrix (Fin m) (Fin n) ℤ) := ∑ i, ∑ j, (A i j).natAbs
  let h := ∑ A ∈ maps, value A
  obtain ⟨c,_,est⟩ := intMap_height_bound K n h
  refine ⟨max 1 c,le_max_left ..,?_⟩
  intro A mem x
  have entries (i j) : (A i j).natAbs ≤ h :=
    (Finset.single_le_sum (f := fun l ↦ (A i l).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (f := fun t ↦ ∑ l, (A t l).natAbs) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)).trans (Finset.single_le_sum (f := value) (fun _ _ ↦ Nat.zero_le _) mem))
  exact (est m A entries x).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Height.mulHeight_pos _).le)

theorem conicProjection_pointTransfer (S : Set (Vec (Alg K) 4)) (A : Matrix (Fin 3) (Fin 4) ℤ)
    (q : Poly K 3) (hom : q.IsHomogeneous 2)
    (inj : Set.InjOn (intMap (k := Alg K) A) (Submodule.span (Alg K) S : Set _))
    (image : intMap A '' S = {x | eval x (geometric q) = 0})
    (D : ℝ) (pos : 0 ≤ D) (bound : ∀ x : Vec K 4, Height.mulHeight (intMap A x) ≤ D*Height.mulHeight x)
    (T C : ℝ) (est : CardBound (atHeight (hypersurface q) (D*T)) C) :
    CardBound (atHeight (descPoints (K := K) S) T) C := by
  let ι := algebraMap K (Alg K)
  let W := Submodule.span (Alg K) S
  let X := atHeight (descPoints (K := K) S) T
  let Y := atHeight (hypersurface q) (D*T)
  have recover (x y : Vec K 4) (hx : extendVec ι x ∈ W) (hy : extendVec ι y ∈ W)
      (eq : intMap A x = intMap A y) : x = y := by
    have h := inj hx hy (by rw [← intMap_extend,← intMap_extend,eq])
    exact funext fun i ↦ ι.injective (congrFun h i)
  have inSpan (p : X) : extendVec ι p.val.rep ∈ W := Submodule.subset_span p.property.1
  have ez : extendVec ι (0 : Vec K 4) = 0 := funext fun _ ↦ map_zero ι
  have az : intMap A (0 : Vec K 4) = 0 := by funext i; simp [intMap]
  have nz (p : X) : intMap A p.val.rep ≠ 0 := fun z ↦ p.val.rep_ne_zero
    (recover _ 0 (inSpan p) (ez ▸ W.zero_mem) (z.trans az.symm))
  let proj (p : X) := Projectivization.mk K (intMap A p.val.rep) (nz p)
  have out (p : X) : proj p ∈ Y := by
    have mem : intMap A (extendVec ι p.val.rep) ∈ intMap A '' S := ⟨_,p.property.1,rfl⟩
    rw [image,← intMap_extend] at mem
    have zero : eval (intMap A p.val.rep) q = 0 := by
      apply ι.injective
      exact ((map_eval ι _ q).trans mem).trans ι.map_zero.symm
    obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep K (intMap A p.val.rep) (nz p)
    refine ⟨?_,?_⟩
    · change eval (Projectivization.mk K _ (nz p)).rep q = 0
      rw [← ha,Units.smul_def,hom.eval_smul,zero,mul_zero]
    · change (Projectivization.mk K _ _).mulHeight ≤ _
      rw [Projectivization.mulHeight_mk]
      have height : Height.mulHeight p.val.rep = p.val.mulHeight := by
        simpa only [Projectivization.mulHeight_mk] using congrArg Projectivization.mulHeight p.val.mk_rep
      exact (bound _).trans (mul_le_mul_of_nonneg_left (height.trans_le p.property.2) pos)
  let f (p : X) : Y := ⟨proj p,out p⟩
  have one : Function.Injective f := by
    intro p r eq
    obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp (congrArg Subtype.val eq)
    have smul : extendVec ι (a • r.val.rep) = ι a • extendVec ι r.val.rep := by
      funext i
      simp [extendVec]
    have original := recover (a • r.val.rep) p.val.rep (smul ▸ W.smul_mem _ (inSpan r)) (inSpan p)
      ((intMap_scale A _ a).trans ha)
    exact Subtype.ext (p.val.mk_rep.symm.trans (((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
      ⟨a,original⟩).trans r.val.mk_rep))
  let _ : Finite Y := est.1.to_subtype
  have le := Nat.card_le_card_of_injective f one
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at le
  exact ⟨atHeight_finite _ _,(Nat.cast_le.mpr le).trans est.2⟩

end DimensionGrowth
