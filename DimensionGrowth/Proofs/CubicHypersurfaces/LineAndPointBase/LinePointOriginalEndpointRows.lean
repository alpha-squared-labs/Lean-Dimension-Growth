/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointOriginalRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointSingleTransform
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointPlaneCharacter
import Mathlib.NumberTheory.LegendreSymbol.Complex
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPair

/-! The original cubic, its conjugate-plane mask and both Fourier estimates
on the effective quotient in the count with a base line and isolated points. The eight numerical rows are
fixed before choosing the residue field or either additive character. -/
public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth.LinePoint
open EllipticArtinSchreier

theorem effectiveEndpointRows_of_small (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (support : Claim.fourNormalRows)
    (diagonal : Claim.fourNormalSingle) (f : ℕ) (four : 4≤f) (six : f≤6) :
    let n := f+4
    ∃ (b p₀ : ℕ) (C₁ C₂ : ℝ),0<C₂ ∧ (finiteSupportTable (originalRow f)).length≤b ∧
      ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n),p₀<ringChar k →
      F.IsHomogeneous 3 → singularCodim F 3 →
      geomNormal F 4 f (fun M ↦ lineAndPoints M.base ∧ M.genericallyFinite ∧ (∀ y≠0,affineDim (M.fiber y)≤1)) →
      ∃ (A : Endpoint k n f 4) (S : Set (Vec (Alg k) n)),A.F=F ∧
        complexity A.openSetᶜ b ∧ codimAtLeast A.openSetᶜ 2 ∧ algebraicSet A.openSetᶜ ∧
        complexity S b ∧ codimAtLeast S (f-4) ∧ ∀ (ψ : AddChar k ℂ), ψ≠1 →
        (∀ l, ‖singleFT ψ (centered F {x | geomGrid A.openSet x}) l‖≤C₁*residueSize k^(f+1) ∧
          (¬geomGrid S l → singleFT ψ (centered F {x | geomGrid A.openSet x}) l=0)) ∧
        rows (fun y : Vec k (n+n) ↦ scalarPiece ψ F {x | geomGrid A.openSet x}
          (fun _ _ a r ↦ a*r*(a+r)≠0) (front y) (back y)) (finiteSupportTable (originalRow f)) b C₂ := by
  classical
  intro n
  obtain ⟨d,mask⟩ := conjugateEndpoint n f
  obtain ⟨C₁,p,b₁,single⟩ := diagonal f d
  obtain ⟨b₂,r,C₂,pos,len,pair⟩ := originalNonoppositeFixedRows_of_small base ι orth fourier support f (4+d) four six
  let deleted := n+(3*2^n)*(n+(n+1)+1)
  let b := b₁+b₂+deleted
  refine ⟨b,max 2 (max p r),C₁,C₂,pos,len.trans (by dsimp [b]; omega),?_⟩
  rintro k _ _ F high hom cod ⟨M,⟨J,onto,val⟩,shape,gen,small⟩
  let K := Alg k
  let φ := algebraMap k K
  let : NeZero (2:K) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (Ring.two_ne_zero (by omega : ringChar k≠2))⟩
  obtain ⟨U,two,line,fin,points⟩ := shape
  have same : finrank K (Vec K n)=finrank K (Vec K f × Vec K 4) := by simp [n,finrank_prod]
  let e := LinearEquiv.ofBijective J ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank same).mpr onto,onto⟩
  obtain ⟨A,eqF,_,eqH,eqG,cx,normal,out,cd,del,planes,_,cover,_⟩ :=
    mask k F M e U (by omega) cod val two line fin
  have ind : LinearIndependent K A.H := eqH ▸ M.independent
  have sameM : endpointNormalForms A ind=M := by cases M; simp_all [endpointNormalForms]
  let χ := AddChar.FiniteField.primitiveChar_to_Complex k
  have nt : χ≠1 := by simpa only [AddChar.mulShift_one] using
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive k (a:=1) one_ne_zero)
  obtain ⟨S,sb,sc,estimate⟩ := single k (by omega) A χ nt cx
    (singleIncidence A ind U (sameM ▸ fin) (sameM ▸ small) out cx)
  have closed := finiteSubspaceUnion_algebraic planes cover
  refine ⟨A,S,eqF,del.enlarge (by change deleted≤b; dsimp [b]; omega),cd,closed,
    sb.enlarge (by dsimp [b]; omega),sc,?_⟩
  intro ψ nontrivial
  constructor
  · intro l
    rw [planeComplement_singleFT F hom A.openSet planes cover χ ψ nt nontrivial l]
    simpa only [singleEndpoint_original_eq_centeredFT A χ nt,eqF] using estimate l
  · obtain ⟨V,dims,which⟩ := pair k (by omega) A ind (sameM ▸ gen) (sameM ▸ small) U two (sameM ▸ line)
      (sameM ▸ fin) (sameM ▸ points) out (cx.enlarge (by omega)) normal closed ψ nontrivial
    refine ⟨V,fun a ha ↦ ⟨(dims a ha).1.enlarge (by dsimp [b];omega),(dims a ha).2⟩,?_⟩
    simpa only [original_pair_scalarPiece,eqF] using which

/-- For five and six outputs every nonzero fibre already satisfies the bound. -/
theorem effectiveEndpointRows (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (support : Claim.fourNormalRows)
    (diagonal : Claim.fourNormalSingle) (f : ℕ) (five : 5≤f) (six : f≤6) :
    let n := f+4
    ∃ (b p₀ : ℕ) (C₁ C₂ : ℝ),0<C₂ ∧ (finiteSupportTable (originalRow f)).length≤b ∧
      ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n),p₀<ringChar k →
      F.IsHomogeneous 3 → singularCodim F 3 →
      geomNormal F 4 f (fun M ↦ lineAndPoints M.base ∧ M.genericallyFinite) →
      ∃ (A : Endpoint k n f 4) (S : Set (Vec (Alg k) n)),A.F=F ∧
        complexity A.openSetᶜ b ∧ codimAtLeast A.openSetᶜ 2 ∧ algebraicSet A.openSetᶜ ∧
        complexity S b ∧ codimAtLeast S (f-4) ∧ ∀ (ψ : AddChar k ℂ), ψ≠1 →
        (∀ l, ‖singleFT ψ (centered F {x | geomGrid A.openSet x}) l‖≤C₁*residueSize k^(f+1) ∧
          (¬geomGrid S l → singleFT ψ (centered F {x | geomGrid A.openSet x}) l=0)) ∧
        rows (fun y : Vec k (n+n) ↦ scalarPiece ψ F {x | geomGrid A.openSet x}
          (fun _ _ a r ↦ a*r*(a+r)≠0) (front y) (back y)) (finiteSupportTable (originalRow f)) b C₂ := by
  intro n
  obtain ⟨b,p,C₁,C₂,pos,len,est⟩ := effectiveEndpointRows_of_small base ι orth fourier support diagonal f (by omega) six
  refine ⟨b,max 2 p,C₁,C₂,pos,len,?_⟩
  rintro k _ _ F high hom cod ⟨M,model,shape,gen⟩
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero (by omega : ringChar k≠2))⟩
  exact est k F (by omega) hom cod ⟨M,model,shape,gen,smallFibres M five shape⟩

end DimensionGrowth.LinePoint
