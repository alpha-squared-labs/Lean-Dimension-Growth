/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollOpposite
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.QuadricSystems.SingleLineQuadricImageProjective
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimTwoPrimeBox
import DimensionGrowth.Proofs.ExponentialSums.Differencing.Differencing
import DimensionGrowth.Proofs.Arithmetic.GoodReduction.IdealShifts
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourOriginalRows
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantQuotientRows
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixProjective
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.PoissonBudget
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockOppositeHigh

/-! The quarter-scale box and projective count for the entire geometric
cubic surface image of the single-line count with surface image, over every fixed number field
and with arbitrary residual cubic and original vertex. -/
public noncomputable section
open Module MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SingleLineCubicScroll
open ExceptionalFour (traceTable traceTable_quarter allOppositeTable allOpposite_quarter)

theorem primeBox_of_open (H : EtaleData) (hEndpointOrthogonality : EndpointOrthogonality.OpenEndpointOrthogonality H)
    (fourier : Claim.fourierSupport H) (fibre : GeometricFibreRanks H)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 8≤n) :
    ∃ c > (0:ℝ), ∃ (p : ℕ) (B₀ : ℝ), ∀ B ≥ B₀, ∀ (I J : Ideal (𝓞 K)),
      I∈primeDyad K (B^(3/4:ℝ)) → ∀ (big : J∈primeDyad K (B^(5/4:ℝ))), I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ (F : Poly (𝓞 K) n), F.IsHomogeneous 3 → map (Ideal.Quotient.mk I) F≠0 →
        p<ringChar (𝓞 K ⧸ J) → let G := map (Ideal.Quotient.mk J) F
        geoForm 3 G → singularCodim G 3 ∧ geomNormal G 4 4 NormalForms.singleLineCubicImage →
        CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2)) := by
  obtain ⟨C,a,z,p,pos,nonop⟩ := residueNonoppositeRows_of_open H hEndpointOrthogonality fourier fibre n
  obtain ⟨b,opposite⟩ := allOppositeRows n
  let R := quotientFrequencyTable (n-8) traceTable
  let Q := quotientFrequencyTable (n-8) allOppositeTable
  have exps : ∀ s∈R++Q,(1+(1:ℝ)/4)*s.1-(1/4)*s.2≤(n:ℝ)-3-1/4 := by
    intro s hs
    rcases List.mem_append.mp hs with h|h
    · exact quotientFrequency_quarterExponent hn _ (fun u hu ↦ (traceTable_quarter u hu).trans_eq (by norm_num)) s h
    · exact quotientFrequency_quarterExponent hn _ (fun u hu ↦ (allOpposite_quarter u hu).trans_eq (by norm_num)) s h
  obtain ⟨c,cp,T,box⟩ := scaledMaskedTable_goodPrimeBox
    (arithmeticDisplacementBudget_of_boxes boxesAndGrid_proved)
    ⟨twoPrimeDifference,arithmeticTwoPrimeDifference,vertexDisplacement_budget⟩
    K n z (a+b) (by omega) (C+2) (R++Q) (1/4) (by norm_num) (by norm_num) exps
  refine ⟨c,cp,max 3 p,T,?_⟩
  intro B high I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let fieldSize := Fintype.ofFinite (𝓞 K ⧸ J)
  let _ := fieldSize
  intro F hom nz chr G geo family
  let k := 𝓞 K ⧸ J
  have char : 3<ringChar k := (le_max_left ..).trans_lt chr
  obtain ⟨Z,del,cut,nonopRows⟩ := nonop k ((le_max_right ..).trans_lt chr) G geo family.1 family.2
  have rk := (residueQuotient _ char geo family.1 family.2).1
  apply box B high I J (by simpa only [show 1-(1:ℝ)/4=3/4 by norm_num] using small)
    (by simpa only [show 1+(1:ℝ)/4=5/4 by norm_num] using big) apart F hom nz (by rw [rk];norm_num)
    Z del cut
  intro inst ψ nt
  have instEq : inst=fieldSize := Subsingleton.elim ..
  subst inst
  let V (v : Vec k (n+n)) := scalarPiece ψ G {x | ¬geomGrid Z x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front v) (back v)
  let W (v : Vec k (n+n)) := scalarPiece ψ G Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front v) (back v)
  have first : rows V R a C := nonopRows ψ nt
  have last : rows W Q b 2 := opposite k G ψ char geo family.1 family.2 nt
  refine ⟨fun v ↦ V v+W v,rows_add pos.le (by norm_num) first last,fun h _ l ↦ ?_⟩
  change _ ≤ ‖V (Fin.append h l)+W (Fin.append h l)‖
  simp only [V,W,show front (Fin.append h l)=h from funext (Fin.append_left h l),
    show back (Fin.append h l)=l from funext (Fin.append_right h l)]
  exact le_rfl

theorem primeBox (H : EtaleData) (hEndpointOrthogonality : Claim.nonsplitOrthogonality H)
    (fourier : Claim.fourierSupport H) (fibre : GeometricFibreRanks H)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 8≤n) :
    ∃ c > (0:ℝ), ∃ (p : ℕ) (B₀ : ℝ), ∀ B ≥ B₀, ∀ (I J : Ideal (𝓞 K)),
      I∈primeDyad K (B^(3/4:ℝ)) → ∀ (big : J∈primeDyad K (B^(5/4:ℝ))), I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ (F : Poly (𝓞 K) n), F.IsHomogeneous 3 → map (Ideal.Quotient.mk I) F≠0 →
        p<ringChar (𝓞 K ⧸ J) → let G := map (Ideal.Quotient.mk J) F
        geoForm 3 G → singularCodim G 3 ∧ geomNormal G 4 4 NormalForms.singleLineCubicImage →
        CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2)) :=
  primeBox_of_open H hEndpointOrthogonality fourier fibre K n hn

private theorem scaledFamily {K : Type} [Field K] {n : ℕ} {F : Poly K n} {a : K}
    (geo : geoForm 3 F) (nz : a≠0) (family : singularCodim F 3 ∧ geomNormal F 4 4 NormalForms.singleLineCubicImage) :
    singularCodim (a • F) 3 ∧ geomNormal (a • F) 4 4 NormalForms.singleLineCubicImage := by
  let φ := algebraMap K (Alg K)
  have np : φ a≠0 := (map_ne_zero φ).mpr nz
  have scale : geometric (a • F)=C (φ a)*geometric F := by simp [geometric,φ,smul_eq_C_mul]
  have sing : singularCone (geometric (a • F))=singularCone (geometric F) := by
    rw [scale]
    ext x
    simp [singularCone,np]
  refine ⟨?_,?_⟩
  · obtain ⟨d,dim,fit⟩ := family.1
    exact ⟨d,sing ▸ dim,fit⟩
  obtain ⟨s,root⟩ := IsAlgClosed.exists_pow_nat_eq (φ a) (by decide : 0<3)
  have ns : s≠0 := fun h ↦ np (by simpa [h] using root.symm)
  obtain ⟨Q,⟨L,onto,values⟩,model⟩ := family.2
  let M := L.comp (s • LinearMap.id)
  refine ⟨Q,⟨M,?_,?_⟩,model⟩
  · intro z
    obtain ⟨x,hx⟩ := onto z
    exact ⟨s⁻¹ • x,show L (s • s⁻¹ • x)=z from by rw [smul_inv_smul₀ ns,hx]⟩
  · intro x
    have val : eval x (geometric (a • F))=eval (s • x) (geometric F) := by
      have homog : (geometric F).IsHomogeneous 3 := geo.1.map φ
      rw [scale,homog.eval_smul,root,eval_mul,eval_C]
    exact val.trans (values (s • x))

/-- Uniform sharp projective count in the original number-field height for
the cubic surface-image case of the single-line count with surface image. -/
theorem sharp_of_reductionCertificate_of_open (good : Claim.goodReduction) (H : EtaleData) (hEndpointOrthogonality : EndpointOrthogonality.OpenEndpointOrthogonality H)
    (fourier : Claim.fourierSupport H) (fibre : GeometricFibreRanks H)
    (cert : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ),2≤T → F.IsHomogeneous 3 →
        (∀ i,integralWidth (F.coeff i : K) T) → let g := map (algebraMap (𝓞 K) K) F
        geoForm 3 g → (singularCodim g 3 ∧ geomNormal g 4 4 NormalForms.singleLineCubicImage) →
        ∃ z : 𝓞 K,z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧ ∀ (l : Type) [Field l]
          (ρ : 𝓞 K →+* l),ρ z≠0 → geoForm 3 (map ρ F) ∧ singularCodim (map ρ F) 3 ∧
            geomNormal (map ρ F) 4 4 NormalForms.singleLineCubicImage) :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      sharp K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 4 NormalForms.singleLineCubicImage) := by
  intro K _ _ n
  by_cases hn : 8≤n
  · obtain ⟨c,cp,p,T,box⟩ := primeBox_of_open H hEndpointOrthogonality fourier fibre K n hn
    let family (k : Type) [Field k] (F : Poly k n) := singularCodim F 3 ∧ geomNormal F 4 4 NormalForms.singleLineCubicImage
    apply sharp_of_scaledIntegralBoxes K n (family K) scaledFamily
    exact cubicIntegralBox_of_residueEstimate good K n p family (3/4) (5/4) (by norm_num) (by norm_num)
      (cert K n) ⟨c,cp,T,box⟩
  · refine ⟨1,zero_lt_one,?_⟩
    rintro F geo B two ⟨_,M,⟨L,onto,_⟩,shape⟩
    have dim := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_prod,finrank_fin_fun,finrank_fin_fun] at dim
    omega

theorem sharp_of_reductionCertificate (good : Claim.goodReduction) (H : EtaleData) (hEndpointOrthogonality : Claim.nonsplitOrthogonality H)
    (fourier : Claim.fourierSupport H) (fibre : GeometricFibreRanks H)
    (cert : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ),2≤T → F.IsHomogeneous 3 →
        (∀ i,integralWidth (F.coeff i : K) T) → let g := map (algebraMap (𝓞 K) K) F
        geoForm 3 g → (singularCodim g 3 ∧ geomNormal g 4 4 NormalForms.singleLineCubicImage) →
        ∃ z : 𝓞 K,z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧ ∀ (l : Type) [Field l]
          (ρ : 𝓞 K →+* l),ρ z≠0 → geoForm 3 (map ρ F) ∧ singularCodim (map ρ F) 3 ∧
            geomNormal (map ρ F) 4 4 NormalForms.singleLineCubicImage) :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      sharp K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 4 NormalForms.singleLineCubicImage) :=
  sharp_of_reductionCertificate_of_open good H hEndpointOrthogonality fourier fibre cert

end DimensionGrowth.SingleLineCubicScroll
