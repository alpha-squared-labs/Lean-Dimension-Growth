/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineConjugateMask
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineSingleEndpoint
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.ResidueEndpointBox
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourier
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeNormalResidueQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.GenericallyFiniteNormalVertex
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import all DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.NormalSectionSingularPoints
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointPlaneCharacter
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-! The endpoint and the frequency support in `Claim.singleLineSmallFibers` can both be chosen
before the additive character. Scaling the original coordinates preserves
the cubic zero set and every plane in the deleted orbit. -/
public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

/-- For an effective `Claim.singleLineSmallFibers` model the original descended mask omits a
codimension-two locus. The same bounded support and amplitude apply
to every nontrivial additive character on the given residue field. -/
theorem singleLine_maskedTransform (f : ℕ) (hf : 1≤f) :
    let n := f+4
    ∃ (C : ℝ) (b : ℕ), ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n),
      F.IsHomogeneous 3 → ringChar k≠2 →
      geomNormal F 4 f (fun M ↦ singleLine M.base ∧ M.genericallyFinite ∧
        ∀ y≠0, affineDim (M.fiber y)≤1) →
      ∃ (A : Endpoint k n f 4) (S : Set (Vec (Alg k) n)), A.F=F ∧
        complexity A.openSet b ∧ complexity A.normalOpen b ∧
        complexity A.openSetᶜ b ∧ codimAtLeast A.openSetᶜ 2 ∧
        (∀ u∈A.normalOpen, (fun i ↦ eval u (A.H i))≠0) ∧
        (∃ li : LinearIndependent (Alg k) A.H, let M := endpointNormalForms A li
          singleLine M.base ∧ M.genericallyFinite ∧ ∀ y≠0,affineDim (M.fiber y)≤1) ∧
        complexity S b ∧ codimAtLeast S (f-4) ∧
        ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ l,
          ‖singleFT ψ (centered F {x | geomGrid A.openSet x}) l‖≤C*residueSize k^(f+1) ∧
          (¬geomGrid S l → singleFT ψ (centered F {x | geomGrid A.openSet x}) l=0) := by
  classical
  intro n
  obtain ⟨d,mask⟩ := singleLine_conjugateEndpoint n f
  obtain ⟨C,b,transform⟩ := singleLine_singleEndpoint f d
  let deleted := n+(3*2^n)*(n+(n+1)+1)
  refine ⟨C,4+d+deleted+b,?_⟩
  rintro k _ _ F hom odd ⟨M,⟨L,sur,values⟩,line,gen,small⟩
  let K := Alg k
  let φ := algebraMap k K
  let : NeZero (2:K) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (Ring.two_ne_zero odd)⟩
  have same : finrank K (Vec K n)=finrank K (Vec K f × Vec K 4) := by simp [n,finrank_prod]
  let e := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank same).mpr sur,sur⟩
  obtain ⟨A,eqF,_,eqH,eqG,cx,normal,active,cod,comp,planes,_,union,_⟩ :=
    mask k F M e hom hf values line gen small
  have li : LinearIndependent K A.H := eqH ▸ M.independent
  have sameM : endpointNormalForms A li=M := by cases M; simp_all [endpointNormalForms]
  let χ := AddChar.FiniteField.primitiveChar_to_Complex k
  have nt : χ≠1 := by simpa only [AddChar.mulShift_one] using
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive k (a:=1) one_ne_zero)
  obtain ⟨S,sb,sc,estimate⟩ := transform k A χ li nt odd cx (sameM ▸ line)
    (sameM ▸ small) (sameM ▸ active)
  let g := centered F {x | geomGrid A.openSet x}
  refine ⟨A,S,eqF,cx.enlarge (by omega),normal.enlarge (by omega),comp.enlarge (by change deleted≤_; omega),
    cod,?_,⟨li,sameM ▸ ⟨line,gen,small⟩⟩,sb.enlarge (by omega),sc,?_⟩
  · intro u hu zero
    apply active u hu
    funext i
    change eval u (M.outputs i)=0
    rw [←eqH]
    exact congrFun zero i
  intro ψ nontrivial l
  change ‖singleFT ψ g l‖≤_ ∧ (_ → singleFT ψ g l=0)
  rw [planeComplement_singleFT F hom A.openSet planes union χ ψ nt nontrivial l]
  simpa only [eqF] using estimate l

/-- Reinstating all original vertex directions adds one to the amplitude
exponent and to the frequency codimension for each such direction.
The endpoint of the effective quotient is retained for paired estimates. -/
theorem singleLine_originalMaskedTransform (n f : ℕ) (hf : 1≤f) :
    let s := f+4
    ∃ (C : ℝ) (b : ℕ), ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n), 3<ringChar k →
      geoForm 3 F → geomNormal F 4 f (fun M ↦ singleLine M.base ∧ M.genericallyFinite ∧
        ∀ y≠0,affineDim (M.fiber y)≤1) →
      ∃ (A : Endpoint k s f 4) (L : Vec k n →ₗ[k] Vec k s) (O S : Set (Vec (Alg k) n)),
        Function.Surjective L ∧ F=linearPullback L A.F ∧
        (∃ li : LinearIndependent (Alg k) A.H, let M := endpointNormalForms A li
          singleLine M.base ∧ M.genericallyFinite ∧ ∀ y≠0,affineDim (M.fiber y)≤1) ∧
        (∀ u∈A.normalOpen, (fun i ↦ eval u (A.H i))≠0) ∧ complexity A.openSet b ∧
        (∀ x,geomGrid O x ↔ geomGrid A.openSet (L x)) ∧ complexity O b ∧ complexity Oᶜ b ∧ codimAtLeast Oᶜ 2 ∧
        complexity S b ∧ codimAtLeast S ((f-4)+(n-s)) ∧
        ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ l,
          ‖singleFT ψ (centered F {x | geomGrid O x}) l‖≤C*residueSize k^(n-s+f+1) ∧
          (¬geomGrid S l → singleFT ψ (centered F {x | geomGrid O x}) l=0) := by
  classical
  intro s
  obtain ⟨C,b,down⟩ := singleLine_maskedTransform f hf
  obtain ⟨d,image⟩ := linearImage_chartBound s n b
  refine ⟨max 0 C,n+b+d,?_⟩
  intro k _ _ F char geo model
  have odd : ringChar k≠2 := by omega
  let φ := algebraMap k (Alg k)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (Ring.two_ne_zero odd)⟩
  obtain ⟨_,G,L,onto,eq,geoG,shape⟩ := normalForms_residueQuotient _
    (fun M _ h present hom ↦ M.genericallyFinite_effective present h.2.1 hom) char geo model
  obtain ⟨A,V,eqG,mask,_,bad,cod,active,present,cv,dv,ft⟩ := down k G geoG.1 odd shape
  obtain ⟨J,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have split (x) : L (J x)=x := DFunLike.congr_fun right x
  let P := (L.toMatrix'.map φ).mulVecLin
  let D := ((quotientFourierFrequency L).toMatrix'.map φ).mulVecLin
  let O := P ⁻¹' A.openSet
  let S := D '' V
  have rank := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
  have ker : finrank k L.ker=n-s := by dsimp only [s];omega
  have dim : dimAtMost V (s-(f-4):ℕ) := by
    rcases dv with empty | ⟨_,le⟩
    · exact Or.inl empty
    · exact dimAtMost_of_affineDim_le _ le
  obtain ⟨cs,ds⟩ := image (Alg k) V D _ cv dim
  have lifted : codimAtLeast S ((f-4)+(n-s)) := by
    apply Or.inr
    constructor
    · dsimp only [s];omega
    · rw [show n-((f-4)+(n-s))=s-(f-4) by dsimp only [s];omega]
      exact affineDim_le_of_dimAtMost ds
  have grid (x : Vec k n) : geomGrid O x ↔ geomGrid A.openSet (L x) := by
    change P (extendVec φ x)∈A.openSet ↔ extendVec φ (L x)∈A.openSet
    rw [show P (extendVec φ x)=_ from geometricQuotient_extendVec L x]
  refine ⟨A,L,O,S,onto,eq.trans (congrArg _ eqG.symm),present,active,mask.enlarge (by omega),grid,
    (complexity_linearPullback P mask).enlarge (by omega),(complexity_linearPullback P bad).enlarge (by omega),
    codimAtLeast_surjectivePreimage P (geometricQuotient_surjective L onto) cod,cs.enlarge (by omega),lifted,?_⟩
  intro ψ nt l
  let g := centered G {x | geomGrid A.openSet x}
  have pulled : centered F {x | geomGrid O x}=g ∘ L := by
    funext x
    simp only [g,centered,Set.mem_ofPred_eq,grid,eq,eval_linearPullback,Function.comp_apply]
  let v := quotientFourierFrequency J l
  have lift := singleFT_surjectivePullback ψ nt L J split g l
  rw [pulled]
  by_cases equal : quotientFourierFrequency L v=l
  · rw [lift.1 equal,norm_mul,norm_pow,Complex.norm_natCast,ker,
      show n-s+f+1=(n-s)+(f+1) by omega,pow_add]
    have limit : ‖singleFT ψ g v‖≤max 0 C*residueSize k^(f+1) :=
      (ft ψ nt v).1.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg (Nat.cast_nonneg _) _))
    refine ⟨?_,fun off ↦ ?_⟩
    · calc
        _ ≤ (residueSize k)^(n-s)*(max 0 C*residueSize k^(f+1)) :=
          mul_le_mul_of_nonneg_left limit (pow_nonneg (Nat.cast_nonneg _) _)
        _ = _ := by ring
    · have out : ¬geomGrid V v := fun mem ↦ off ⟨_,mem,(geometricQuotient_extendVec (quotientFourierFrequency L) v).trans
          (congrArg (extendVec φ) equal)⟩
      rw [show singleFT ψ g v=0 from (ft ψ nt v).2 out,mul_zero]
  · rw [lift.2 equal,norm_zero]
    exact ⟨mul_nonneg (le_max_left ..) (pow_nonneg (Nat.cast_nonneg _) _),fun _ ↦ rfl⟩

/-- The omitted original box and the opposite-scalar error use the
same endpoint as the single transform, for each prime and every shift. -/
theorem singleLine_residueMaskBounds (K : Type) [Field K] [NumberField K]
    (n f : ℕ) (hf : 1≤f) (D : ℝ) (hD : 1≤D) :
    let s := f+4
    ∃ (C T : ℝ) (b : ℕ), ∀ (J : Ideal (𝓞 K)) [J.IsMaximal],
      letI := Ideal.Quotient.field J
      ∀ [Fintype (𝓞 K ⧸ J)] (F : Poly (𝓞 K ⧸ J) n), 3<ringChar (𝓞 K ⧸ J) → geoForm 3 F →
      geomNormal F 4 f (fun M ↦ singleLine M.base ∧ M.genericallyFinite ∧
        ∀ y≠0,affineDim (M.fiber y)≤1) →
      ∃ (A : Endpoint (𝓞 K ⧸ J) s f 4) (L : Vec (𝓞 K ⧸ J) n →ₗ[𝓞 K ⧸ J] Vec (𝓞 K ⧸ J) s)
        (U S : Set (Vec (Alg (𝓞 K ⧸ J)) n)), Function.Surjective L ∧ F=linearPullback L A.F ∧
        (∃ li : LinearIndependent (Alg (𝓞 K ⧸ J)) A.H, let M := endpointNormalForms A li
          singleLine M.base ∧ M.genericallyFinite ∧ ∀ y≠0,affineDim (M.fiber y)≤1) ∧
        (∀ u∈A.normalOpen, (fun i ↦ eval u (A.H i))≠0) ∧ complexity A.openSet b ∧
        (∀ x,geomGrid U x ↔ geomGrid A.openSet (L x)) ∧
        complexity U b ∧ complexity Uᶜ b ∧ codimAtLeast Uᶜ 2 ∧
        complexity S b ∧ codimAtLeast S ((f-4)+(n-s)) ∧
        let O := {x | geomGrid U x}
        let red (x : Vec (𝓞 K) n) := Ideal.Quotient.mk J ∘ x
        (∀ (ψ : AddChar (𝓞 K ⧸ J) ℂ),ψ≠1 → ∀ l,
          ‖singleFT ψ (centered F O) l‖≤T*residueSize (𝓞 K ⧸ J)^(n-s+f+1) ∧
          (¬geomGrid S l → singleFT ψ (centered F O) l=0)) ∧
        ∀ B≥(1:ℝ), (2:ℝ)^finrank ℚ K*(D*B)<J.absNorm →
          CardBound {x : Vec (𝓞 K) n | (∀ i,integralWidth (x i:K) (D*B)) ∧ red x∉O} (C*B^(n-2)) ∧
          ∀ (h : Vec (𝓞 K) n) (W : Vec (𝓞 K) n → ℂ), (Function.support W).Finite →
            (∀ x, ‖W x‖≤1) → (∀ x, W x≠0 → ∀ i,integralWidth (x i:K) (D*B) ∧ integralWidth ((x+h) i:K) (D*B)) →
            ‖∑' x : Vec (𝓞 K) n, W x*(if appendMask O (red h) (red x) then 0 else
              (oppositePhysicalKernel F (red h) (red x):ℂ))‖ ≤ C*B^(n-2)/(J.absNorm:ℝ) := by
  classical
  intro s
  obtain ⟨T,b,single⟩ := singleLine_originalMaskedTransform n f hf
  obtain ⟨c,_,original⟩ := residueConstructible_box K n b D hD
  obtain ⟨d,_,opposite⟩ := codimTwo_oppositeDeletion K n b D hD
  refine ⟨max c d,T,b,?_⟩
  intro J _
  let _ := Ideal.Quotient.field J
  intro _ F char geo shape
  obtain ⟨A,L,U,S,sur,eq,frame,active,complex,pull,mask,comp,cod,cx,sc,ft⟩ := single _ F char geo shape
  refine ⟨A,L,U,S,sur,eq,frame,active,complex,pull,mask,comp,cod,cx,sc,ft,?_⟩
  intro B hB diam
  have dim : dimAtMost Uᶜ (n-2:ℕ) := by
    rcases cod with empty | ⟨_,le⟩
    · exact Or.inl empty
    · exact dimAtMost_of_affineDim_le _ le
  have bound := original B hB J diam Uᶜ (n-2) (Nat.sub_le ..) comp dim
  have pos : 0≤B^(n-2) := pow_nonneg (zero_le_one.trans hB) _
  refine ⟨bound.weaken (mul_le_mul_of_nonneg_right (le_max_left ..) pos),?_⟩
  intro h W finite unit width
  have pair := opposite B hB J diam F Uᶜ comp cod h W finite unit width
  have openEq : {y | ¬geomGrid Uᶜ y}={y | geomGrid U y} := by
    ext x; simp [geomGrid]
  rw [openEq] at pair
  exact pair.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) pos) (Nat.cast_nonneg _))

end DimensionGrowth
