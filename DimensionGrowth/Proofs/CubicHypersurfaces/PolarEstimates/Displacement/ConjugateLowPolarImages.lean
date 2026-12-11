/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.ConjugatePolarFactorGeometry
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceSplitMemberCount
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceSplitPolar
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights
import DimensionGrowth.Proofs.Arithmetic.Divisibility.FlagDivisibility
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.HessianFlagNormal

/-! Divisibility in the flag on the second rational hyperplane of a short original difference
outside the intersection of the two conjugate radicals. The short span is formed inside the
section vertex, so the cubic boundary on the fixed hyperplane is invariant under this span. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- The original quotient images on a nonvertex polar in the
alpha-zero classes. The constant is uniform in the original double
flag, its coefficients, the two radical spaces and the displacement. -/
theorem conjugateLowPolar_openImage (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 0<n)
    (A₀ η : ℝ) (one : 1 ≤ A₀) (pos : 0 < η) :
    ∃ c > (0:ℝ), ∀ (F : Poly K n) (B : ℝ) (H I D : Submodule K (Vec K n))
      (A A' S S' : Submodule (Alg K) (Vec (Alg K) n)) (r : ℕ),
      geoForm 3 F → singularCodim F 3 → 2 ≤ B → coeffHeight F ≤ A₀*B^A₀ →
      normalFlag (geometric F) A S (baseSpace H) r → normalFlag (geometric F) A' S' (baseSpace H) r →
      finrank (Alg K) S+3=n → finrank (Alg K) A=finrank (Alg K) A' →
      A≠A' → S≠S' → A≤S ⊓ S' → A'≤S ⊓ S' →
      baseSpace I=A ⊓ A' → baseSpace D=A ⊔ A' →
      ∀ σ : Alg K ≃ₐ[K] Alg K, extendVec (n:=n) σ.toRingHom '' (A : Set (Vec (Alg K) n)) = (A' : Set _) →
      let E := D ⊓ sectionVertexSpace F H
      let T := (2:ℝ)^finrank ℚ K*B
      let U := integralBoxSpan E T
      ∀ h∈E, h∉I → h∈integralBox K n T →
        CardBound (U.mkQ '' {x∈zeroBox F B | x∉H ∧ eval x (polar F h)=0})
          (c*planeHeight U*B^((n:ℝ)-finrank K U-2+η)) := by
  obtain ⟨d,hd,spanHeight⟩ := integralBoxSpan_height_le_pow latticeMinima K n
  obtain ⟨f,hf,factorHeight⟩ := cubicPolarFactor_normalHeight K n hn
  let R := (2:ℝ)^finrank ℚ K
  let M := max (max (A₀+1) (n:ℝ)) (max (d*R^n) (f*A₀*R))
  have aM : A₀+1 ≤ M := (le_max_left ..).trans (le_max_left ..)
  have nM : (n:ℝ) ≤ M := (le_max_right ..).trans (le_max_left ..)
  have dM : d*R^n ≤ M := (le_max_left ..).trans (le_max_right ..)
  have fM : f*A₀*R ≤ M := (le_max_right ..).trans (le_max_right ..)
  have mOne : 1 ≤ M := by linarith
  obtain ⟨c,divide⟩ := divisibilityOnFlag K n 3 M η mOne pos
  refine ⟨max 1 c,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro F B H I D A A' S S' r geo cod two coeff flag flag' width same ne ns cross cross' inter sum σ conj E T U h mem off short
  have dimH : finrank K H+1=n := baseSpace_finrank H ▸ flag.2.2.1
  obtain ⟨x,hx,nonzero⟩ := cubic_proper_on_hyperplane geo H dimH
  let ι := algebraMap K (Alg K)
  have properH : ∃ x∈baseSpace H, eval x (geometric F)≠0 := ⟨extendVec ι x,Submodule.subset_span ⟨_,hx,rfl⟩,
    fun z ↦ nonzero (ι.injective ((MvPolynomial.map_eval ι x F).trans (z.trans ι.map_zero.symm)))⟩
  have size := (sharedFlag_intersectionFlag (geo.1.map ι) flag flag' width same ne ns cross cross' properH).1
  have codOne : finrank (Alg K) (S ⊔ S' : Submodule (Alg K) (Vec (Alg K) n))+1=finrank (Alg K) (baseSpace H) := by
    have dh := flag.2.2.1; omega
  obtain ⟨a,na,ker,hHt⟩ := hyperplane_normal_height H dimH
  obtain ⟨b,nb,fac,different,proper⟩ := conjugateRadicals_groundSecondFactor geo cod H I D flag flag' cross cross'
    codOne inter sum σ conj mem off a na ker
  have defined {v : Vec K n} (nz : v≠0) : linForm v≠0 := by
    intro eq; apply nz; funext i
    simpa [linForm,Pi.single_apply] using congrArg (eval (Pi.single i (1:K))) eq
  have nv : h∉vertex F := fun z ↦ (mul_ne_zero (defined na) (defined nb)) (fac.symm.trans z)
  let J := (dotProductEquiv K _ b).ker
  have dimJ : finrank K J+1=n := by
    simpa only [J,finrank_fin_fun] using (dotProductEquiv K _ b).finrank_ker_add_one_of_ne_zero ((dotProductEquiv K _).map_ne_zero_iff.mpr nb)
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have ro : 1≤R := one_le_pow₀ (by norm_num)
  have toOne : 1≤T := one_le_mul_of_one_le_of_one_le ro bo
  have promote {C e : ℝ} (cM : C ≤ M) (eM : e ≤ M) : C*B^e ≤ M*B^M :=
    mul_le_mul cM (Real.rpow_le_rpow_of_exponent_le bo eM) (Real.rpow_nonneg bp.le _) (zero_le_one.trans mOne)
  have formSize (v : Vec K n) (nz : v≠0) (dvd : linForm v ∣ polar F h) : Height.mulHeight v ≤ M*B^M := calc
    _ ≤ f*coeffHeight F*(R*B) := factorHeight F v h T geo.1 nz dvd nv toOne short
    _ ≤ f*(A₀*B^A₀)*(R*B) := by gcongr
    _ = (f*A₀*R)*B^(A₀+1) := by rw [Real.rpow_add_one bp.ne']; ring
    _ ≤ _ := promote fM aM
  have uHt : planeHeight U ≤ M*B^M := calc
    _ ≤ d*(R*B)^n := spanHeight E T toOne
    _ = (d*R^n)*B^(n:ℝ) := by rw [mul_pow,Real.rpow_natCast,mul_assoc]
    _ ≤ _ := promote dM nM
  have sig := conjugateRadicals_groundSumSingular geo.1 flag flag' (cross'.trans inf_le_left) sum
  have normals := splitPolar_radicalInFactors geo.1 D sig mem.1 a b na nb fac
  have shortSub : U ≤ E := integralBoxSpan_le .. 
  have inj : U ≤ J ⊓ H := fun v hv ↦ ⟨(normals v (shortSub hv).1).2,(shortSub hv).2.1⟩
  have image := divide J H U F B two inj dimH different
    ((hyperplane_height_le_givenNormal J b nb rfl).trans (formSize b nb (fac ▸ dvd_mul_left ..)))
    (hHt.trans (formSize a na (fac ▸ dvd_mul_right ..))) uHt geo.1 (coeff.trans (promote (by linarith) (by linarith))) proper
    (fun z hz u hu ↦ (sectionVertex_invariant F H dimH).2.2 z hz.2 u (shortSub hu).2)
  have exponent : (finrank K J:ℝ)-finrank K U-1+η = (n:ℝ)-finrank K U-2+η := by
    have t : (finrank K J:ℝ)+1=n := by exact_mod_cast dimJ
    linarith
  rw [exponent] at image
  apply (image.subset (S:=U.mkQ '' {x∈zeroBox F B | x∉H ∧ eval x (polar F h)=0}) (Set.image_mono ?_)).weaken
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (Height.mulHeight_pos _).le)
      (Real.rpow_nonneg bp.le _)
  · rintro z ⟨inBox,out,zero⟩
    have value (v : Vec K n) : eval z (linForm v)=v ⬝ᵥ z := by simp [linForm,dotProduct]
    rw [fac,map_mul,value,value] at zero
    exact ⟨(mul_eq_zero.mp zero).resolve_left (fun eq ↦ out (ker ▸ (show z∈(dotProductEquiv K _ a).ker from eq))),out,inBox⟩

end DimensionGrowth
