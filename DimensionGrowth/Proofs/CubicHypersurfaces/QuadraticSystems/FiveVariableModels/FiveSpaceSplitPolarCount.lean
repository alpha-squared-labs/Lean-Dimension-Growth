/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceSplitPolar
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyDisplacements
import DimensionGrowth.Proofs.Arithmetic.Divisibility.FlagDivisibility
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars

/-! Both open factor hyperplanes and their closed intersection for an
actual split polar. The cubic is tested on their common trace in the
original coordinates before applying divisibility on each flag. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- An original linear trace of codimension at least two satisfies
the per-displacement count modulo every subspace it contains. -/
theorem smallRadical_linearTraceImage (lattice : Claim.latticeMinima) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (η : ℝ) (hη : 0 < η) : ∃ c > (0:ℝ), ∀ (U V : Submodule K (Vec K n)) (B : ℝ),
      U ≤ V → finrank K V+2 ≤ n → 2 ≤ B →
      CardBound (U.mkQ '' ((V:Set _) ∩ integralBox K n B))
        (c*planeHeight U*B^((n:ℝ)-finrank K U-2+η)) := by
  obtain ⟨D,hD,pack⟩ := shortSubspaceBox_count lattice K n
  obtain ⟨c,hc,image⟩ := quotientPolarImages_of_ambient K n ((n:ℝ)-2+η) D (zero_lt_one.trans_le hD)
  refine ⟨c,hc,?_⟩
  intro U V B sub dim big
  rw [show (n:ℝ)-finrank K U-2+η = ((n:ℝ)-2+η)-finrank K U by ring]
  apply image U B ((V:Set _) ∩ integralBox K n B) (V:Set _) big
    (fun _ hx ↦ hx.2) (fun _ hx _ hu ↦ V.add_mem hx.1 (sub hu))
  intro t large
  have unit : 1 ≤ t := by linarith
  let W := integralBoxSpan V t
  have rank := Submodule.finrank_mono (integralBoxSpan_le V t)
  change finrank K W ≤ finrank K V at rank
  apply (pack V t unit).weaken
  calc
    D*t^finrank K W/planeHeight W ≤ D*t^finrank K W := div_le_self (by positivity) (Height.one_le_mulHeight _)
    _ ≤ _ := by
      rw [← Real.rpow_natCast t (finrank K W)]
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hD)
      apply Real.rpow_le_rpow_of_exponent_le unit
      have le : (finrank K W:ℝ)+2 ≤ n := by exact_mod_cast (by omega : finrank K W+2 ≤ n)
      linarith

/-- When the cubic has a nonzero restriction to the joint trace of
the distinct factor hyperplanes, DIVFLAG counts both open pieces.
The trace itself costs the same amount by the original linear grid. -/
theorem smallRadical_splitPolarProperTrace (lattice : Claim.latticeMinima) (flag : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (D η : ℝ) (one : 1 ≤ D) (pos : 0 < η) :
    ∃ c > (0:ℝ), ∀ (F : Poly K n) (A U : Submodule K (Vec K n)) (h a b : Vec K n) (B : ℝ),
      F.IsHomogeneous 3 → (A:Set _) ⊆ singularCone F → U ≤ A → h ∈ A →
      polar F h=linForm a*linForm b → a ≠ 0 → b ≠ 0 → 2 ≤ B →
      (∀ z ∈ A, effective (polar F z) ≤ effective (polar F h)) →
      let J := LinearMap.ker (dotProductEquiv K _ a)
      let H := LinearMap.ker (dotProductEquiv K _ b)
      J ≠ H → (∃ x ∈ J ⊓ H, eval x F ≠ 0) → coeffHeight F ≤ D*B^D →
      planeHeight U ≤ D*B^D → planeHeight J ≤ D*B^D → planeHeight H ≤ D*B^D →
      CardBound (U.mkQ '' {x ∈ zeroBox F B | eval x (polar F h)=0})
        (c*planeHeight U*B^((n:ℝ)-finrank K U-2+η)) := by
  classical
  obtain ⟨f,divide⟩ := flag K n 3 D η one pos
  obtain ⟨t,ht,trace⟩ := smallRadical_linearTraceImage lattice K n η pos
  let c := max 1 f
  have hc : 0 < c := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨c+c+t,by positivity,?_⟩
  intro F A U h a b B hom sing sub hh factor na nb big maximal J H different proper coeff hU hJ hH
  have bp : 0 < B := by linarith
  let V := J ⊓ H
  have jd : finrank K J+1=n := by
    simpa [J] using (dotProductEquiv K _ a).finrank_ker_add_one_of_ne_zero ((dotProductEquiv K _).map_ne_zero_iff.mpr na)
  have hd : finrank K H+1=n := by
    simpa [H] using (dotProductEquiv K _ b).finrank_ker_add_one_of_ne_zero ((dotProductEquiv K _).map_ne_zero_iff.mpr nb)
  have cross : ¬ J ≤ H := fun inc ↦ different (Submodule.eq_of_le_of_finrank_eq inc (by omega))
  have cross' : ¬ H ≤ J := fun inc ↦ different.symm (Submodule.eq_of_le_of_finrank_eq inc (by omega))
  have vr : finrank K V+2 ≤ n := by
    have strict : V < J := lt_of_le_of_ne inf_le_left fun eq ↦ cross (eq ▸ (inf_le_right : V ≤ H))
    have lt := Submodule.finrank_lt_finrank_of_lt strict
    omega
  have inTrace : U ≤ V := fun u hu ↦ splitPolar_radicalInFactors hom A sing hh a b na nb factor _ (sub hu)
  have inv (x : Vec K n) (hx : x ∈ V) (u : Vec K n) (hu : u ∈ U) : eval (x+u) F=eval x F :=
    maximalSplitPolar_boundaryInvariant hom A sing hh a b factor maximal x hx.1 hx.2 u (sub hu)
  have swapped : H ⊓ J=V := inf_comm ..
  let budget := planeHeight U*B^((n:ℝ)-finrank K U-2+η)
  have bound (W T : Submodule K (Vec K n)) (meet : W ⊓ T=V) (dim : finrank K W+1=n)
      (dim' : finrank K T+1=n) (different : ¬W ≤ T) (wHeight : planeHeight W ≤ D*B^D) (tHeight : planeHeight T ≤ D*B^D) :
      CardBound (U.mkQ '' {x | x ∈ W ∧ x ∉ T ∧ x ∈ zeroBox F B}) (c*budget) := by
    have res := divide W T U F B big (meet ▸ inTrace) dim' different wHeight tHeight hU hom coeff (meet ▸ proper)
      (fun x hx u hu ↦ inv x (meet ▸ hx) u hu)
    have dims : (finrank K W:ℝ)+1=n := by exact_mod_cast dim
    rw [show (finrank K W:ℝ)-finrank K U-1+η=(n:ℝ)-finrank K U-2+η by linarith,mul_assoc] at res
    exact res.weaken (mul_le_mul_of_nonneg_right (le_max_right ..) (mul_nonneg (Height.mulHeight_pos _).le (Real.rpow_nonneg bp.le _)))
  have onTrace := trace U V B inTrace vr big
  rw [mul_assoc] at onTrace
  have total := ((bound J H rfl jd hd cross hJ hH).union (bound H J swapped hd jd cross' hH hJ)).union onTrace
  apply (total.subset (S:=U.mkQ '' {x ∈ zeroBox F B | eval x (polar F h)=0}) ?_).weaken
  · change c*budget+c*budget+t*budget ≤ (c+c+t)*planeHeight U*B^((n:ℝ)-finrank K U-2+η)
    exact le_of_eq (by dsimp only [budget]; ring)
  · rintro _ ⟨x,⟨box,van⟩,rfl⟩
    rw [factor,map_mul] at van
    have value (v : Vec K n) : eval x (linForm v)=v ⬝ᵥ x := by simp [linForm,dotProduct]
    simp only [value] at van
    by_cases ax : x ∈ J
    · by_cases bx : x ∈ H
      · exact Or.inr ⟨x,⟨⟨ax,bx⟩,box.1⟩,rfl⟩
      · exact Or.inl (Or.inl ⟨x,⟨ax,bx,box⟩,rfl⟩)
    · exact Or.inl (Or.inr ⟨x,⟨(mul_eq_zero.mp van).resolve_left ax,ax,box⟩,rfl⟩)

/-- The polynomial height budget for DIVFLAG holds in the actual
difference box. Both normals divide a nonzero polar of the given
displacement. Every minimum of the short span is at most the enlarged
box width. Only the nonvanishing of the cubic on the joint trace is
needed beyond the maximal split-polar geometry. -/
theorem smallRadical_splitPolarProperImage (lattice : Claim.latticeMinima) (flag : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 0 < n) (A₀ η : ℝ) (one : 1 ≤ A₀) (pos : 0 < η) :
    ∃ c > (0:ℝ), ∀ (F : Poly K n) (A : Submodule K (Vec K n)) (h a b : Vec K n) (B : ℝ),
      F.IsHomogeneous 3 → 2 ≤ B → coeffHeight F ≤ A₀*B^A₀ → (A:Set _) ⊆ singularCone F → h ∈ A →
      let R := (2:ℝ)^finrank ℚ K
      h ∈ integralBox K n (R*B) → h ∉ vertex F →
      polar F h=linForm a*linForm b → a ≠ 0 → b ≠ 0 →
      (∀ z ∈ A, effective (polar F z) ≤ effective (polar F h)) →
      let J := LinearMap.ker (dotProductEquiv K _ a)
      let H := LinearMap.ker (dotProductEquiv K _ b)
      J ≠ H → (∃ x ∈ J ⊓ H, eval x F ≠ 0) →
      let U := integralBoxSpan A (R*B)
      CardBound (U.mkQ '' {x ∈ zeroBox F B | eval x (polar F h)=0})
        (c*planeHeight U*B^((n:ℝ)-finrank K U-2+η)) := by
  obtain ⟨d,hd,minima⟩ := lattice K n
  obtain ⟨q,hq,height⟩ := polarHyperplane_height K n hn
  let R := (2:ℝ)^finrank ℚ K
  have ro : 1 ≤ R := one_le_pow₀ (by norm_num)
  let D := max (max (A₀+1) (n:ℝ)) (max (d*R^n) (q*A₀*R))
  have aD : A₀+1 ≤ D := (le_max_left ..).trans (le_max_left ..)
  have nD : (n:ℝ) ≤ D := (le_max_right ..).trans (le_max_left ..)
  have dD : d*R^n ≤ D := (le_max_left ..).trans (le_max_right ..)
  have qD : q*A₀*R ≤ D := (le_max_right ..).trans (le_max_right ..)
  have do₁ : 1 ≤ D := by linarith
  obtain ⟨c,hc,count⟩ := smallRadical_splitPolarProperTrace lattice flag K n D η do₁ pos
  refine ⟨c,hc,?_⟩
  intro F A h a b B hom big coeff sing hh _ short nv factor na nb maximal J H diff proper U
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have scale : 1 ≤ R*B := one_le_mul_of_one_le_of_one_le ro bo
  have promoted : coeffHeight F ≤ D*B^D := coeff.trans (mul_le_mul (by linarith)
    (Real.rpow_le_rpow_of_exponent_le bo (by linarith)) (Real.rpow_nonneg bp.le _) (zero_le_one.trans do₁))
  have stable : integralBoxSpan U (R*B) = U := le_antisymm (integralBoxSpan_le ..)
    (Submodule.span_mono (fun _ hx ↦ ⟨Submodule.subset_span hx,hx.2⟩))
  have uBound : planeHeight U ≤ D*B^D := calc
    _ ≤ d*∏ i : Fin (finrank K U), relMinimum U (i.val+1) := (minima U).1
    _ ≤ d*∏ _ : Fin (finrank K U), R*B := by
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hd)
      exact Finset.prod_le_prod₀ (fun i _ ↦ zero_le_one.trans (relMinimum_one_le U (by omega) i.isLt))
        (fun i _ ↦ relMinimum_le_of_rank U (zero_le_one.trans scale) (by rw [stable]; exact i.isLt))
    _ = d*(R*B)^finrank K U := by rw [Fin.prod_const]
    _ ≤ d*(R*B)^n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ scale
      (U.finrank_le.trans_eq (finrank_fin_fun K))) (zero_le_one.trans hd)
    _ = (d*R^n)*B^(n:ℝ) := by rw [mul_pow,Real.rpow_natCast,mul_assoc]
    _ ≤ _ := mul_le_mul dD (Real.rpow_le_rpow_of_exponent_le bo nD) (Real.rpow_nonneg bp.le _) (zero_le_one.trans do₁)
  have hBound (V : Submodule K (Vec K n)) (dim : finrank K V+1=n) (van : ∀ x ∈ V, eval x (polar F h)=0) :
      planeHeight V ≤ D*B^D := calc
    _ ≤ q*coeffHeight F*(R*B) := height F V h (R*B) hom dim van nv scale short
    _ ≤ q*(A₀*B^A₀)*(R*B) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left coeff hq.le) (zero_le_one.trans scale)
    _ = (q*A₀*R)*B^(A₀+1) := by rw [Real.rpow_add_one bp.ne']; ring
    _ ≤ _ := mul_le_mul qD (Real.rpow_le_rpow_of_exponent_le bo aD) (Real.rpow_nonneg bp.le _) (zero_le_one.trans do₁)
  have value (v x : Vec K n) : eval x (linForm v)=v ⬝ᵥ x := by simp [linForm,dotProduct]
  apply count F A U h a b B hom sing (integralBoxSpan_le ..) hh factor na nb big maximal diff proper promoted uBound
  · apply hBound J (by
      simpa [J] using (dotProductEquiv K _ a).finrank_ker_add_one_of_ne_zero ((dotProductEquiv K _).map_ne_zero_iff.mpr na))
    intro x hx
    rw [factor,map_mul,value,show a ⬝ᵥ x=0 from hx,zero_mul]
  · apply hBound H (by
      simpa [H] using (dotProductEquiv K _ b).finrank_ker_add_one_of_ne_zero ((dotProductEquiv K _).map_ne_zero_iff.mpr nb))
    intro x hx
    rw [factor,map_mul,value b,show b ⬝ᵥ x=0 from hx,mul_zero]

end DimensionGrowth
