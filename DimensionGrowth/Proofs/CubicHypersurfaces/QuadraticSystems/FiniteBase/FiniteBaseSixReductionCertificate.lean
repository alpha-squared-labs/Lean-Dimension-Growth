/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSixProjective
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseChartFiniteness
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseFrameParameters
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RationalIncidenceReduction
import DimensionGrowth.Proofs.Algebra.Polynomials.FactorSpecialization

/-! One bounded-norm arithmetic certificate for the rational model of the endpoint incidence
estimates for quadratic outputs. On a fixed pivot chart the exact coefficient tuple varies in a
finite geometric fibre. Rational specialization therefore preserves a point over the residue field
in the selected coefficient zero pattern. -/

public noncomputable section
open Matrix MvPolynomial Module NumberField
open scoped Classical
namespace DimensionGrowth

theorem finiteBaseSix_reductionCertificate (K : Type) [Field K] [NumberField K] (n : ℕ) :
    finiteBaseSixReductionCertificate K n := by
  let I := AffineTerms n 3
  let p := Fintype.card I
  let e : I ≃ Fin p := Fintype.equivFin _
  let m := finiteBaseParameterCount n
  let R := Poly ℤ (p+m)
  let X₀ (j : Fin p) : R := X (Fin.castAdd m j)
  let Y₀ (j : Fin m) : R := X (Fin.natAdd p j)
  let P := affineFromCoefficients (fun j : AffineTerms n 3 ↦ X₀ (e j))
  let d := finiteBaseFrameDecode (n:=n) Y₀
  have hQ := (finiteBaseFrameDecode_hom (n:=n) Y₀).1
  have hG := (finiteBaseFrameDecode_hom (n:=n) Y₀).2
  obtain ⟨H,models⟩ := finiteBaseSix_fixedFrameTests P d.1 d.2.1 d.2.2 hQ hG
  obtain ⟨V,pivots⟩ := normalFramePivot_tests d.1
  let U := H∪V
  obtain ⟨D,reduce⟩ := finiteRationalPattern_reduction K (p:=p) (m:=m) U
  refine ⟨D,?_⟩
  intro F T large hom width F₀ _ frame
  let a : Vec (𝓞 K) p := fun j ↦ F.coeff (e.symm j).val
  let ι := algebraMap (𝓞 K) K
  let κ := algebraMap K (Alg K)
  let read {k : Type} [Field k] (t : Vec k p) (w : Vec k m) : R →+* k := eval₂Hom (Int.castRingHom k) (Fin.append t w)
  have specialized {k : Type} [Field k] (t : Vec k p) (w : Vec k m) :
      (d.1.map (read t w),fun i ↦ map (read t w) (d.2.1 i),map (read t w) d.2.2)=finiteBaseFrameDecode w := by
    have tail : (read t w) ∘ Y₀=w := by
      funext j
      change eval₂ (Int.castRingHom k) (Fin.append t w) (X (Fin.natAdd p j))=w j
      rw [eval₂_X,Fin.append_right]
    exact (finiteBaseFrameDecode_map (read t w) Y₀).trans (congrArg (finiteBaseFrameDecode (n:=n)) tail)
  have equation {k : Type} [Field k] (ρ : 𝓞 K →+* k) (w : Vec k m) :
      map (read (ρ ∘ a) w) P=map ρ F := by
    rw [show P=_ from rfl,map_affineFromCoefficients,←affineFromCoefficients_recover F hom.totalDegree_le,map_affineFromCoefficients]
    apply congrArg (affineFromCoefficients (n:=n) (e:=3))
    funext j
    change eval₂ (Int.castRingHom k) (Fin.append (ρ ∘ a) w) (X (Fin.castAdd m (e j)))=ρ (F.coeff j.val)
    rw [eval₂_X,Fin.append_left]
    simp [a]
  obtain ⟨N⟩ := finiteBaseSix_normalizedFrame frame
  let z : FiniteBaseFrameTriple K n := (N.matrix,N.system.outputs,N.system.residual)
  let w := finiteBaseFrameEncode z
  have solved : finiteBaseFrameDecode w=z := finiteBaseFrameDecode_encode z N.system.quadratic N.system.cubic
  let φ := read (ι ∘ a) w
  have old := (specialized (ι ∘ a) w).trans solved
  have ma : d.1.map φ=N.matrix := congrArg Prod.fst old
  have qu : (fun i ↦ map φ (d.2.1 i))=N.system.outputs := congrArg (fun t : FiniteBaseFrameTriple K n ↦ t.2.1) old
  have re : map φ d.2.2=N.system.residual := congrArg (fun t : FiniteBaseFrameTriple K n ↦ t.2.2) old
  have gq (i) : N.geometricSystem.outputs i=map (κ.comp φ) (d.2.1 i) := by
    rw [N.outputs,←MvPolynomial.map_map,congrFun qu]
    rfl
  let M : NormalForms (Alg K) 4 6 := {N.geometricSystem with residual:=geometric N.system.residual,cubic:=N.system.cubic.map κ}
  have oldData : finiteBaseSixFrameAt P d.1 d.2.1 d.2.2 φ := by
    refine ⟨ma ▸ N.onto,?_,qu ▸ N.system.independent,M,gq,?_,N.finiteBase,N.finiteGeneric⟩
    · rw [ma,qu,re]
      exact (equation ι w).trans N.equation
    · rw [←MvPolynomial.map_map,re]
      rfl
  have chart : normalFramePivot (d.1.map φ) N.normalColumns N.tangentColumns := ma ▸ N.pivot
  let t := κ ∘ (ι ∘ a)
  have finite : {y : Vec (Alg K) m | ∀ h∈U,φ h=0 ↔ read t y h=0}.Finite := by
    apply ((finiteBaseSix_chartData_finite (map (κ.comp ι) F) N.normalColumns N.tangentColumns).preimage
      (finiteBaseFrameDecode_injective (R:=Alg K) (n:=n)).injOn).subset
    intro y same
    let ψ := read t y
    have incoming := (models K (Alg K) φ ψ (fun v hv ↦ same v (Finset.mem_union_left _ hv))).mp oldData
    have piv := pivots K (Alg K) φ ψ (fun v hv ↦ same v (Finset.mem_union_right _ hv)) _ _ chart
    obtain ⟨rk,pol,_,O,outputs,residual,base,gen⟩ := (finiteBaseSixFrameAt_algebraicallyClosed
      P d.1 d.2.1 d.2.2 hQ hG ψ).mp incoming
    have decoded := specialized t y
    have mat : d.1.map ψ=(finiteBaseFrameDecode y).1 := congrArg Prod.fst decoded
    have qs : (fun i ↦ map ψ (d.2.1 i))=(finiteBaseFrameDecode y).2.1 :=
      congrArg (fun v : FiniteBaseFrameTriple (Alg K) n ↦ v.2.1) decoded
    have rs : map ψ d.2.2=(finiteBaseFrameDecode y).2.2 := congrArg (fun v : FiniteBaseFrameTriple (Alg K) n ↦ v.2.2) decoded
    refine ⟨mat ▸ piv,mat ▸ rk,?_,O,fun i ↦ (outputs i).trans (congrFun qs i),residual.trans rs,base,gen⟩
    rw [←mat,←qs,←rs,←pol]
    exact (equation (κ.comp ι) y).symm
  obtain ⟨z,nz,bound,keep⟩ := reduce a w T large (fun j ↦ width _) finite
  refine ⟨z,nz,bound,?_⟩
  intro l _ ρ good
  obtain ⟨y,same⟩ := keep l ρ good
  let ψ := read (ρ ∘ a) y
  have specializedData := (models K l φ ψ (fun v hv ↦ same v (Finset.mem_union_left _ hv))).mp oldData
  exact (equation ρ y) ▸ finiteBaseSixFrameAt_residue hQ hG specializedData

/-- The count for six outputs with finite projective base in the original relative projective
height, using two-prime and trace estimates. -/
theorem finiteBaseSixOutputs_proved (endpoint : Claim.endpointInjection)
    (budget : Claim.arithmeticDisplacementBudget) (good : Claim.goodReduction) (top : Claim.topDegreeTwists)
    (gauss : Claim.quadraticAndScalarSums) (difference : Claim.twoPrimeDifference) : Claim.finiteBaseSixOutputs :=
  fun K _ _ n ↦ finiteBaseSix_sharpOfCertificate good K n (finiteBaseSix_reductionCertificate K n)
    (finiteBaseSix_goodPrimeBox budget difference gauss endpoint top K n)

end DimensionGrowth
