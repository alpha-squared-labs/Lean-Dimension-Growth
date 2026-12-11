/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilRadicalTrace
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceSplitMemberCount
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.InvariantResidualHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.HessianFlagNormal
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars

/-! Quotient images on the two rational factor hyperplanes of an actual polar in the regular
quotient count in eight effective variables. Bounds for the normal heights come from the short
difference itself. The quotient and its height are the same on both hyperplanes. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- On one split factor, the closed trace is counted as a linear space.
For the complement a single actual point specifies a residual quadric
of controlled height. Divisibility on its nonzero invariant trace
saves the second power of the original box width. -/
theorem pencilRadical_factorImage (lattice : Claim.latticeMinima) (flag : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 0<n) (D η : ℝ) (one : 1≤D) (pos : 0<η) :
    ∃ c > (0:ℝ), ∀ (F : Poly K n) (S A U W : Submodule K (Vec K n)) (a : Vec K n) (B : ℝ),
      F.IsHomogeneous 3 → 2≤B → a≠0 → finrank K S+2=n → finrank K W+1=n →
      W ⊓ (dotProductEquiv K _ a).ker=S → A≤pencilTangentRadical F S → U≤A →
      (∀ x∈S, eval x F=0) → (∀ v∉S, ∃ x∈S, eval x (polar F v)≠0) →
      coeffHeight F≤D*B^D → Height.mulHeight a≤D*B^D → planeHeight W≤D*B^D → planeHeight U≤D*B^D →
      CardBound (U.mkQ '' ((W : Set _) ∩ zeroBox F B)) (c*planeHeight U*B^((n:ℝ)-finrank K U-2+η)) := by
  obtain ⟨p,hp,qHeight⟩ := traceResidualQuadric_height K n hn
  let M := max D (max (p*D^2) (2*D+2))
  have dM : D≤M := le_max_left ..
  have cM : p*D^2≤M := (le_max_left ..).trans (le_max_right ..)
  have eM : 2*D+2≤M := (le_max_right ..).trans (le_max_right ..)
  have mOne := one.trans dM
  obtain ⟨q,hq,count⟩ := smallRadical_quadricBoundaryImage lattice flag K n M η mOne pos
  obtain ⟨l,hl,linear⟩ := smallRadical_linearTraceImage lattice K n η pos
  refine ⟨l+q,add_pos hl hq,?_⟩
  intro F S A U W a B hom big na sd wd meet radical sub van detect hf ha hw hu
  let H := (dotProductEquiv K _ a).ker
  let X := (W : Set _) ∩ zeroBox F B
  have uS : U≤S := fun x hx ↦ ((mem_pencilTangentRadical ..).mp (radical (sub hx))).1
  have closed := linear U S B uS sd.le big
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  let t := B^((n:ℝ)-finrank K U-2+η)
  have nonneg : 0≤planeHeight U*t := mul_nonneg (Height.mulHeight_pos _).le (Real.rpow_nonneg bp.le _)
  by_cases openPt : ∃ x∈X, x∉H
  · obtain ⟨s,hs,off⟩ := openPt
    let Q := traceResidualQuadric F a s
    obtain ⟨on,proper,invariant⟩ := pencilRadical_residualTrace hom S A W radical van detect a s meet hs.1 off hs.2.2
    have promote : D*B^D≤M*B^M := mul_le_mul dM (Real.rpow_le_rpow_of_exponent_le bo dM)
      (Real.rpow_nonneg bp.le _) (zero_le_one.trans mOne)
    have sizeQ : coeffHeight Q≤M*B^M := calc
      _ ≤ p*coeffHeight F*Height.mulHeight a*B^2 := qHeight F a s B hom na bo hs.2.1
      _ ≤ p*(D*B^D)*(D*B^D)*B^2 := by gcongr
      _ = (p*D^2)*B^(2*D+2) := by
        rw [Real.rpow_add bp, mul_comm 2 D,show B^(D*2)=(B^D)^2 from Real.rpow_mul_natCast bp.le D 2,
          Real.rpow_two]
        ring
      _ ≤ _ := mul_le_mul cM (Real.rpow_le_rpow_of_exponent_le bo eM) (Real.rpow_nonneg bp.le _) (zero_le_one.trans mOne)
    have hd : finrank K H+1=n := by simpa [H] using
      (dotProductEquiv K _ a).finrank_ker_add_one_of_ne_zero ((dotProductEquiv K _).map_ne_zero_iff.mpr na)
    have onQ := count Q W H U B big wd hd (fun le ↦ off (le hs.1)) (meet.symm ▸ uS)
      (hw.trans promote) ((hyperplane_height_le_givenNormal H a na rfl).trans (ha.trans promote))
      (hu.trans promote) (traceResidualQuadric_homogeneous hom a s) sizeQ (meet.symm ▸ proper)
      (fun x hx u h ↦ invariant x (meet ▸ hx) u (sub h))
    apply ((closed.union onQ).subset (S:=U.mkQ '' X) ?_).weaken
    · rw [add_mul,add_mul]
    · rintro _ ⟨x,hx,rfl⟩
      by_cases cut : x∈H
      · exact Or.inl ⟨x,⟨meet ▸ ⟨hx.1,cut⟩,hx.2.1⟩,rfl⟩
      · exact Or.inr ⟨x,⟨hx.1,hx.2.1,on x hx.1 cut hx.2.2⟩,rfl⟩
  · apply (closed.subset (S:=U.mkQ '' X) (Set.image_mono ?_)).weaken
    · change l*planeHeight U*t≤(l+q)*planeHeight U*t
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hq.le) nonneg
    · intro x hx
      have cut : x∈H := by_contra (fun off ↦ openPt ⟨x,hx,off⟩)
      exact ⟨meet ▸ ⟨hx.1,cut⟩,hx.2.1⟩

/-- A split rank-two member of the radical polar pencil. Both factor
heights are polynomial in the height of the cubic and the width of the
mark. This bound is uniform in the choice of the marked difference. -/
theorem pencilRadical_splitImage (lattice : Claim.latticeMinima) (flag : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 0<n) (D η : ℝ) (one : 1≤D) (pos : 0<η) :
    ∃ c > (0:ℝ), ∀ (F : Poly K n) (S A : Submodule K (Vec K n)) (h a b : Vec K n) (B : ℝ),
      F.IsHomogeneous 3 → 2≤B → coeffHeight F≤D*B^D → finrank K S+2=n →
      (∀ x∈S, eval x F=0) → (∀ v∉S, ∃ x∈S, eval x (polar F v)≠0) → A≤pencilTangentRadical F S →
      h∈A → h∉vertex F → h∈integralBox K n ((2:ℝ)^finrank ℚ K*B) → 2≤effective (polar F h) →
      a≠0 → b≠0 → polar F h=linForm a*linForm b →
      let U := integralBoxSpan A ((2:ℝ)^finrank ℚ K*B)
      CardBound (U.mkQ '' {x∈zeroBox F B | eval x (polar F h)=0}) (c*planeHeight U*B^((n:ℝ)-finrank K U-2+η)) := by
  obtain ⟨d,hd,spanHeight⟩ := integralBoxSpan_height_le_pow lattice K n
  obtain ⟨f,hf,factorHeight⟩ := cubicPolarFactor_normalHeight K n hn
  let R := (2:ℝ)^finrank ℚ K
  have ro : 1≤R := one_le_pow₀ (by norm_num)
  let M := max (max (D+1) (n:ℝ)) (max (d*R^n) (f*D*R))
  have dM : D+1≤M := (le_max_left ..).trans (le_max_left ..)
  have nM : (n:ℝ)≤M := (le_max_right ..).trans (le_max_left ..)
  have jM : d*R^n≤M := (le_max_left ..).trans (le_max_right ..)
  have qM : f*D*R≤M := (le_max_right ..).trans (le_max_right ..)
  have mOne : 1≤M := by linarith
  obtain ⟨c,hc,count⟩ := pencilRadical_factorImage lattice flag K n hn M η mOne pos
  refine ⟨c+c,add_pos hc hc,?_⟩
  intro F S A h a b B hom big coeff size van detect rad hh nv short high na nb factor U
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have scale := one_le_mul_of_one_le_of_one_le ro bo
  have promote {x e : ℝ} (hx : x≤M) (he : e≤M) : x*B^e≤M*B^M :=
    mul_le_mul hx (Real.rpow_le_rpow_of_exponent_le bo he) (Real.rpow_nonneg bp.le _) (zero_le_one.trans mOne)
  have sizeU : planeHeight U≤M*B^M := calc
    _ ≤ d*(R*B)^n := spanHeight A _ scale
    _ = (d*R^n)*B^(n:ℝ) := by rw [mul_pow,Real.rpow_natCast,mul_assoc]
    _ ≤ _ := promote jM nM
  have sizeFactor (v : Vec K n) (nz : v≠0) (dvd : linForm v∣polar F h) : Height.mulHeight v≤M*B^M := calc
    _ ≤ f*coeffHeight F*(R*B) := factorHeight F v h _ hom nz dvd nv scale short
    _ ≤ f*(D*B^D)*(R*B) := by gcongr
    _ = (f*D*R)*B^(D+1) := by rw [Real.rpow_add_one bp.ne']; ring
    _ ≤ _ := promote qM dM
  let J := (dotProductEquiv K _ a).ker
  let H := (dotProductEquiv K _ b).ker
  have trace : J ⊓ H=S := pencilRadical_splitTrace hom S size (rad hh) high a b na nb factor
  have aHeight := sizeFactor a na (factor ▸ dvd_mul_right ..)
  have bHeight := sizeFactor b nb (factor ▸ dvd_mul_left ..)
  have dim (v : Vec K n) (nonzero : v≠0) : finrank K (dotProductEquiv K _ v).ker+1=n := by
    simpa only [finrank_fin_fun] using
      (dotProductEquiv K _ v).finrank_ker_add_one_of_ne_zero ((dotProductEquiv K _).map_ne_zero_iff.mpr nonzero)
  have fSize := coeff.trans (promote (by linarith) (by linarith))
  have first := count F S A U J b B hom big nb size (dim a na) trace rad (integralBoxSpan_le ..) van detect fSize
    bHeight ((hyperplane_height_le_givenNormal J a na rfl).trans aHeight) sizeU
  have second := count F S A U H a B hom big na size (dim b nb) ((inf_comm H J).trans trace) rad
    (integralBoxSpan_le ..) van detect fSize aHeight ((hyperplane_height_le_givenNormal H b nb rfl).trans bHeight) sizeU
  apply ((first.union second).subset (S:=U.mkQ '' {x∈zeroBox F B | eval x (polar F h)=0}) ?_).weaken
  · rw [add_mul,add_mul]
  · rintro _ ⟨x,⟨hx,vanish⟩,rfl⟩
    have val (v : Vec K n) : eval x (linForm v)=v ⬝ᵥ x := by simp [linForm,dotProduct]
    rw [factor,map_mul,val,val] at vanish
    rcases mul_eq_zero.mp vanish with ax | bx
    · exact Or.inl ⟨x,⟨ax,hx⟩,rfl⟩
    · exact Or.inr ⟨x,⟨bx,hx⟩,rfl⟩

end DimensionGrowth
