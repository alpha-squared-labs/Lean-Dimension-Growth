/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Divisibility.FlagDivisibilityPrepared
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFrameHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights

/-! `divisibilityOnFlag` over an arbitrary fixed number field.
The estimate counts images in the given quotient by
`D`, and carries one factor of the original Plücker height of `D`. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

private theorem flagFixedRankCount (K : Type) [Field K] [NumberField K] (n m b d : ℕ) (A η : ℝ)
    (hA : 1 ≤ A) (hη : 0 < η) : ∃ C > (0:ℝ),
      ∀ (W H D : Submodule K (Vec K n)) (P : Poly K n) (B : ℝ), 2 ≤ B →
      finrank K (coordinateAnnihilator D) = m → finrank K W = (b+1)+finrank K D →
      D ≤ W ⊓ H → finrank K H + 1 = n → ¬ W ≤ H →
      planeHeight W ≤ A*B^A → planeHeight H ≤ A*B^A → planeHeight D ≤ A*B^A →
      P.IsHomogeneous d → coeffHeight P ≤ A*B^A → (∃ x ∈ W ⊓ H, eval x P ≠ 0) →
      (∀ x ∈ W ⊓ H, ∀ v ∈ D, eval (x+v) P = eval x P) →
      CardBound (D.mkQ '' {x | x ∈ W ∧ x ∉ H ∧ x ∈ zeroBox P B})
        (C*planeHeight D*B^((b:ℝ)+η)) := by
  classical
  obtain ⟨Cw,hCw,coords⟩ := flagQuotientCoordinates K n m (b+1)
  obtain ⟨Cy,hCy,hyper⟩ := flagHyperplaneRows K n
  obtain ⟨Cp,hCp,balance⟩ := cubicFrame_balanceCoefficients K
  let M := max (max Cw Cy) Cp
  have cw : Cw ≤ M := (le_max_left ..).trans (le_max_left ..)
  have cy : Cy ≤ M := (le_max_right ..).trans (le_max_left ..)
  have cp : Cp ≤ M := le_max_right ..
  obtain ⟨t,ht,cap⟩ := constant_times_power_bound (M*A) A
  obtain ⟨p,_,lifts⟩ := flagBoundedLift K n (b+1) t ht
  let a := max t p
  obtain ⟨G,hG,count⟩ := flagPreparedQuotientCount K n b d a η (ht.trans (le_max_left ..)) hη
  refine ⟨G*Cw,mul_pos hG (zero_lt_one.trans_le hCw),?_⟩
  intro W H D P B hB nd wd sub hd cross hW hH hD hom hP proper invariant
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have bound {v C : ℝ} (pos : 0 ≤ C) (upper : C ≤ M) (size : v ≤ A*B^A) : C*v ≤ B^t := calc
    _ ≤ C*(A*B^A) := mul_le_mul_of_nonneg_left size pos
    _ ≤ M*(A*B^A) := mul_le_mul_of_nonneg_right upper (mul_nonneg (zero_le_one.trans hA) (Real.rpow_nonneg bp.le _))
    _ = (M*A)*B^A := (mul_assoc ..).symm
    _ ≤ _ := cap B hB
  have Wsmall : planeHeight W ≤ B^t := by
    simpa only [one_mul] using bound zero_le_one (hCw.trans cw) hW
  obtain ⟨q,w,qs,qker,fibres,unit,vol,box⟩ := coords D W (sub.trans inf_le_left) nd wd
  have weight (i) := (flagWidth_le_product unit i).trans (vol.trans (bound (zero_le_one.trans hCw) cw hD))
  obtain ⟨y,yk,rows⟩ := hyper H hd
  obtain ⟨s,coeff⟩ := balance n P
  let F := (s:K) • P
  have ub : B^t ≤ B^a := Real.rpow_le_rpow_of_exponent_le bo (le_max_left ..)
  have ub' : B^p ≤ B^a := Real.rpow_le_rpow_of_exponent_le bo (le_max_right ..)
  obtain ⟨c,L,nc,ic,into,lift,cols⟩ := lifts B hB W q Wsmall qs (by
    intro T hT x hx i
    have e := box T hT hx i
    exact ⟨e.1,fun v ↦ (e.2 v).trans (mul_le_mul_of_nonneg_right (weight i) (zero_le_one.trans hT))⟩)
  have dker : D ≤ LinearMap.ker y := yk ▸ sub.trans inf_le_right
  obtain ⟨j,hit⟩ := flagChoosePivot y dker (yk ▸ cross) q (fun _ hx ↦ flagChart_kernel fibres hx) L into nc lift
  let σ := Equiv.swap (0 : Fin (b+1)) j
  let π := LinearEquiv.funCongrLeft K K σ
  have axis (i : Fin (b+1)) : π.symm (Pi.single i 1) = Pi.single (σ i) 1 := by
    funext k
    change (Pi.single i (1:K) : Vec K (b+1)) (σ.symm k) = (Pi.single (σ i) (1:K) : Vec K (b+1)) k
    by_cases eq : k = σ i
    · subst k; simp
    · have ne : σ.symm k ≠ i := fun h ↦ eq ((σ.apply_symm_apply k).symm.trans (congrArg σ h))
      rw [Pi.single_eq_of_ne ne,Pi.single_eq_of_ne eq]
  let q' := π.toLinearMap.comp q
  let L' := L.comp π.symm.toLinearMap
  have nz : y (L' (Pi.single 0 1)) ≠ 0 := by
    change y (L (π.symm (Pi.single 0 1))) ≠ 0
    rwa [axis,show σ 0 = j from Equiv.swap_apply_left ..]
  have scale (x) : eval x F = (s:K) * eval x P := by simp [F,smul_eq_C_mul]
  have same : {x | x ∈ W ∧ x ∉ H ∧ x ∈ zeroBox P B} = {x | x ∈ W ∧ y x ≠ 0 ∧ x ∈ zeroBox F B} := by
    ext x
    simp only [Set.mem_ofPred_eq,← yk,LinearMap.mem_ker,zeroBox,scale,mul_eq_zero,or_iff_right s.ne_zero]
  have counted := count B hB W D F y q' L' c (w ∘ σ) dker
    (fun x hx ↦ by change π (q x) = 0; rw [show q x = 0 from qker hx,map_zero])
    (fun x hx z hz ↦ by change π (q x) = π (q z) ↔ _; rw [π.injective.eq_iff]; exact fibres x hx z hz)
    nc ic (fun z ↦ into _) (fun z ↦ by change π (q (L (π.symm z))) = c • z; rw [lift,map_smul,π.apply_symm_apply])
    nz (by simpa only [F,smul_eq_C_mul] using hom.C_mul (s:K))
    (fun e he ↦ (HouseBound.of_width (coeff e he) (one_le_mul_of_one_le_of_one_le hCp (Height.one_le_mulHeight _))).mono
      ((bound (zero_le_one.trans hCp) cp hP).trans ub))
    (by obtain ⟨x,hx,ne⟩ := proper; exact ⟨x,yk ▸ hx,scale x ▸ mul_ne_zero s.ne_zero ne⟩)
    (by intro x hx v hv; rw [scale,scale,invariant x (yk ▸ hx) v hv])
    (fun i ↦ ⟨unit _,(weight _).trans ub⟩)
    (fun i ↦ (rows i).mono ((bound (zero_le_one.trans hCy) cy hH).trans ub))
    (fun i k ↦ by change HouseBound (L (π.symm (Pi.single i 1)) k) _; rw [axis]; exact (cols _ _).mono ub')
    (fun _ hx i ↦ box B bo hx (σ i))
  rw [same]
  apply counted.weaken
  simp only [Function.comp_apply,Equiv.prod_comp]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left vol hG.le) (Real.rpow_nonneg bp.le _)).trans_eq
    (by ring)

/-- The constants are uniform over the finitely many possible dimensions
of the annihilator and of the quotient inside the flag. -/
theorem divisibilityOnFlag : Claim.divisibilityOnFlag := by
  classical
  intro K _ _ n d A η hA hη
  choose C hC count using fun u : Fin (n+1) × Fin (n+1) ↦ flagFixedRankCount K n u.1 u.2 d A η hA hη
  refine ⟨∑ u, C u,?_⟩
  intro W H D P B hB sub hd cross hW hH hD hom hP proper invariant
  have rankW : finrank K W ≤ n := W.finrank_le.trans_eq (Module.finrank_fin_fun K)
  have less : D < W := lt_of_le_of_ne (sub.trans inf_le_left) (fun eq ↦ cross (eq ▸ sub.trans inf_le_right))
  have strict := Submodule.finrank_lt_finrank_of_lt less
  let b := finrank K W - finrank K D - 1
  have wr : finrank K W = (b+1)+finrank K D := by dsimp only [b]; omega
  let u : Fin (n+1) × Fin (n+1) := (⟨finrank K (coordinateAnnihilator D),by have := coordinateAnnihilator_rank D; omega⟩,
    ⟨b,by omega⟩)
  have cap := count u W H D P B hB rfl wr sub hd cross hW hH hD hom hP proper invariant
  have exponent : (Module.finrank K W:ℝ)-Module.finrank K D-1+η = (b:ℝ)+η := by
    have e : (finrank K W:ℝ) = ((b:ℝ)+1)+(finrank K D:ℝ) := by exact_mod_cast wr
    linarith
  rw [exponent]
  exact cap.weaken (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ ↦ (hC i).le) (Finset.mem_univ u))
      (Height.mulHeight_pos _).le) (Real.rpow_nonneg (by linarith : 0 ≤ B) _))

end DimensionGrowth
