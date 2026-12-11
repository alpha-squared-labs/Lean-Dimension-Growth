/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierNormalizationCompactIntegral
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.ParameterProjectiveLineCharts
import TauCeti.AlgebraicGeometry.Pullback.SpecMap

/-! The two standard affine coordinates of the parameter projective
line after extension to an arbitrary parameter algebra. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial HomogeneousLocalization
namespace DimensionGrowth.Fourier
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k]
local notation "gr" => MvPolynomial.homogeneousSubmodule (Fin 2) k
local notation "y₀" => (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)
local notation "y₁" => (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)

private theorem reverse_intersection (v : Spec (.of (k[X]))) :
    polynomialChart k true v ∈ Set.range (polynomialChart k false) ↔ Polynomial.X ∉ v.asIdeal := by
  change reverseChart k v ∈ Set.range (parameterLineChart k) ↔ _
  rw [parameterChart_mem_iff]
  change reverseChart k v ∈ Proj.basicOpen gr y₁ ↔ _
  have d₀ : y₀ ∈ gr 1 := (MvPolynomial.mem_homogeneousSubmodule ..).mpr (MvPolynomial.isHomogeneous_X k 0)
  have eq : reverseChart k ⁻¹ᵁ Proj.basicOpen gr y₁=PrimeSpectrum.basicOpen (Polynomial.X : k[X]) := by
    change Spec.map (reverseEquiv k).toCommRingCatIso.hom ⁻¹ᵁ
      (Proj.awayι gr y₀ d₀ one_pos ⁻¹ᵁ Proj.basicOpen gr y₁)=_
    rw [Proj.awayι_preimage_basicOpen gr d₀ one_pos (coordinate_homogeneous k) one_pos,SpecMap_preimage_basicOpen]
    congr 1
    change reverseEval k (Away.isLocalizationElem d₀ (coordinate_homogeneous k))=Polynomial.X
    rw [Away.isLocalizationElem,Away.lift_mk]
    simp [reversePolynomial,swapVariables,MvPolynomial.renameEquiv_apply,chartPolynomial]
  exact (SetLike.ext_iff.mp eq v).trans (PrimeSpectrum.mem_basicOpen _ v)

private theorem range_left_of_cartesian {X A B T : Scheme.{0}} {u : X ⟶ A} {l : X ⟶ B}
    {i : A ⟶ T} {w : B ⟶ T} (sq : IsPullback u l i w) :
    Set.range l=w ⁻¹' Set.range i := by
  rw [←Scheme.Pullback.range_snd]
  ext y
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨sq.isoPullback.hom v,by rw [←Scheme.Hom.comp_apply,sq.isoPullback_hom_snd]⟩
  · rintro ⟨v,rfl⟩
    exact ⟨sq.isoPullback.inv v,by rw [←Scheme.Hom.comp_apply,sq.isoPullback_inv_snd]⟩

/-- Over every parameter algebra, the original binary projective
line has two polynomial charts. In the reverse chart the finite chart
is exactly the complement of the zero of the reverse coordinate. -/
theorem normalizationProjective_twoCharts (S : Type) [CommRing S] [Algebra k S] :
    ∃ (P : Scheme.{0}) (p : P ⟶ Spec (.of S)) (_ : IsProper p)
      (c : Bool → (Spec (.of (S[X])) ⟶ P)),
      (∀ i, IsOpenImmersion (c i)) ∧ (∀ i, c i ≫ p=Spec.algebraMap S (S[X])) ∧
      (∀ x : P, ∃ i, x ∈ Set.range (c i)) ∧
      (∀ v : Spec (.of (S[X])), c true v ∈ Set.range (c false) ↔ Polynomial.X ∉ v.asIdeal) := by
  let base := Spec.algebraMap k S
  let P := pullback (lineBase k) base
  let p := pullback.snd (lineBase k) base
  let w := pullback.fst (lineBase k) base
  let a := Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k S)))
  let t := Spec.algebraMap S (S[X])
  have sq : IsPullback a t (Spec.algebraMap k (k[X])) base := TauCeti.AlgebraicGeometry.isPullback_SpecMap_polynomial k S
  have scalar (i : Bool) : polynomialChart k i ≫ lineBase k=Spec.algebraMap k (k[X]) := by
    cases i
    · exact chart_over k
    · exact reverseChart_over k
  let c (i : Bool) : Spec (.of (S[X])) ⟶ P :=
    pullback.lift (a ≫ polynomialChart k i) t (by rw [Category.assoc,scalar]; exact sq.w)
  have cps (i : Bool) : c i ≫ p=t := pullback.lift_snd ..
  have cws (i : Bool) : c i ≫ w=a ≫ polynomialChart k i := pullback.lift_fst ..
  have charts (i : Bool) : IsPullback a (c i) (polynomialChart k i) w :=
    IsPullback.of_bot (by rw [cps,scalar]; exact sq) (cws i).symm (IsPullback.of_hasPullback _ _)
  have : IsProper (lineBase k) := lineProper k
  refine ⟨P,p,inferInstance,c,fun i ↦ MorphismProperty.of_isPullback (P:=@IsOpenImmersion) (charts i) inferInstance,
    cps,?_,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := polynomialCharts_cover k (w x)
    exact ⟨i,by rw [range_left_of_cartesian (charts i)]; exact hi⟩
  · intro v
    rw [range_left_of_cartesian (charts false)]
    change w (c true v) ∈ Set.range (polynomialChart k false) ↔ _
    rw [←Scheme.Hom.comp_apply,cws,Scheme.Hom.comp_apply,reverse_intersection]
    change Polynomial.map (algebraMap k S) Polynomial.X ∉ v.asIdeal ↔ _
    rw [Polynomial.map_X]

end DimensionGrowth.Fourier
