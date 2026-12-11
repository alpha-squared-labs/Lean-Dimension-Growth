/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBlockClean
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorConservative
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorAmplitude

/-! Reflection of every perverse upper support bound by one normalized
finite-coefficient Fourier transform, at all geometric points. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (Λ : Type) [CommRing Λ] {X : Scheme.{0}} (s : GeometricPoint X) (M : EtaleModules.{0,0} Λ X)
local notation "Y" => Spec (CommRingCat.of s.residueField)
local notation "A" => forget₂ (ModuleCat.{1} Λ) AddCommGrpCat.{1}
local notation "U" Z:arg => etaleModuleForgetAb.{0,0} Λ Z
local notation "F" => (etaleModuleInverseImage.{0,0} Λ s.hom).obj M
local notation "Γ" => (etaleModuleGlobalSections.{0,0} Λ (Y)).obj (F)

/-- The underlying abelian geometric stalk is the module of sections on
the algebraically closed point, with its coefficient action forgotten. -/
def geometricStalkSectionsIso :
    (smallEtaleStalkAb s.hom).obj ((U X).obj M) ≅ (A).obj (Γ) := by
  let j := 𝟙 (Y)
  let p := Scheme.pointSmallEtale j
  let V := smallEtaleStalkAb j
  let P := V.mapIso ((etaleModuleForgetInverseImageIso.{0,0} Λ s.hom).app M).symm
  let c := Adjunction.leftAdjointUniq (etaleAbelianInverseImageDirectImageAdj.{0,0} s.hom) (smallEtaleAdjunctionAb s.hom)
  let e := P ≪≫ V.mapIso (c.app ((U X).obj M)) ≪≫ (smallEtaleStalkPullbackAbIso s.hom j).app ((U X).obj M)
  let h := etaleModuleConstantSheafGlobalSectionsIso Λ s.residueField (F)
  have : PreservesColimits (A) := ModuleCat.forget₂PreservesColimitsOfSize.{1,0,1,1} Λ
  let m := (p.sheafFiberCompIso (A)).app (F) ≪≫ (A).mapIso (p.sheafFiber.mapIso h.symm ≪≫ p.sheafFiberConstantSheafIso (Γ))
  exact (eqToIso (by rw [show j ≫ s.hom = s.hom from Category.id_comp _]) ≪≫ e.symm) ≪≫ m

/-- Vanishing of the geometric stalk is detected by cardinality one. -/
theorem stalk_zero_iff_order_one :
    IsZero ((smallEtaleStalkAb s.hom).obj ((U X).obj M)) ↔ Nat.card (Γ) = 1 := by
  let e := geometricStalkSectionsIso Λ s M
  constructor
  · intro z
    exact Nat.card_eq_one_iff_unique.mpr ⟨AddCommGrpCat.isZero_iff_subsingleton.mp (z.of_iso e.symm),inferInstance⟩
  · intro h
    exact (AddCommGrpCat.isZero_iff_subsingleton.mpr (Nat.card_eq_one_iff_unique.mp h).1).of_iso e

section Negation
variable (k : Type) [Field k] (m : ℕ)
local notation "V" => Spec (CommRingCat.of (MvPolynomial (Fin m) k))
local notation "π" => fourierVectorBase k m
local notation "v" => vectorNegation k m

private theorem vectorNegation_residueTrdeg_le (x : (V)) : residueTrdeg k (π) x ≤ residueTrdeg k (π) ((v) x) := by
  have : LocallyOfFiniteType (π) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have eq : (v) ≫ (π) = (π) := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    change MvPolynomial.eval₂Hom (algebraMap k (MvPolynomial (Fin m) k)) (-(MvPolynomial.X : Fin m → MvPolynomial (Fin m) k)) (MvPolynomial.C c) = _
    rw [MvPolynomial.eval₂Hom_C]
    rfl
  simpa only [eq,Nat.cast_zero,add_zero] using residueTrdeg_le_of_fibreDim k (π) (v) 0
    (fun y ↦ by
      have : Subsingleton ((v) ⁻¹' {y}) := ⟨fun a b ↦ Subtype.ext ((v).isOpenEmbedding.injective (a.property.trans b.property.symm))⟩
      let := ((v).fiberHomeo y).discreteTopology_iff.mpr (inferInstanceAs (DiscreteTopology ((v) ⁻¹' {y})))
      exact topologicalKrullDim_zero_of_discreteTopology _) x

variable [Fintype k] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj
      (cover k (Polynomial k) Polynomial.X))
    (j : CompactificationOf (Over.mk (fourierVectorBase k m))) (jl : CompactificationOf (Over.mk (affineLineStructureMap k)))
    (sum : ∑ c : k, ψ c = 0) (unit : IsUnit (Fintype.card k : Λ))
local notation "F₀" => normalizedVectorTransform k m Λ ψ B o j
local notation "H" q:arg => DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ (V)) q
attribute [local instance] HasDerivedCategory.standard

include B o j jl sum unit in
/-- The upper bound on one transform implies the original upper bound,
including tests over nonclosed scheme points. -/
theorem normalizedVector_reflectsUpper (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ (V)))
    (a t : ℤ) (h : ℕ) (lo : K.IsGE a) (hi : K.IsLE (a+h))
    (co : ∀ i, a ≤ i → i ≤ a+h → IsConstructibleEtaleModule Λ ((H i).obj K))
    (out : etaleUpperSupport k Λ (π) ((F₀).obj K) t) : etaleUpperSupport k Λ (π) K t := by
  obtain ⟨low,high⟩ := normalizedVector_amplitude k m ψ B o j K a (a+h) lo hi
  have hi' : ((F₀).obj K).IsLE ((a-m)+(h+2*m:ℕ)) := by
    simpa only [show (a-(m:ℤ))+(h+2*m:ℕ) = a+h+m by push_cast; omega] using high
  have sq := vectorSpace_upperSupport k m Λ ψ unit sum B o j ((F₀).obj K) (a-m) t (h+2*m) low hi' out
  intro i s n hn gt
  let neg := s.map (v)
  have hn' : (n:Cardinal) ≤ residueTrdeg k (π) (neg.hom default) :=
    hn.trans (vectorNegation_residueTrdeg_le k m (s.hom default))
  have z := sq i neg n hn' gt
  have card := (stalk_zero_iff_order_one Λ neg _).mp z
  apply (stalk_zero_iff_order_one Λ s _).mpr
  exact (normalizedVectorSquare_stalkCard k m ψ B o j jl sum unit K a h lo hi co i s.hom).symm.trans card

include B o j jl sum unit in
/-- On bounded constructible complexes one finite Fourier transform
preserves and reflects all translates of the perverse upper condition. -/
theorem normalizedVector_upperSupport_iff (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ (V)))
    (a t : ℤ) (h : ℕ) (lo : K.IsGE a) (hi : K.IsLE (a+h))
    (co : ∀ i, a ≤ i → i ≤ a+h → IsConstructibleEtaleModule Λ ((H i).obj K)) :
    etaleUpperSupport k Λ (π) ((F₀).obj K) t ↔ etaleUpperSupport k Λ (π) K t :=
  ⟨normalizedVector_reflectsUpper Λ k m ψ B o j jl sum unit K a t h lo hi co,
   vectorSpace_upperSupport k m Λ ψ unit sum B o j K a t h lo hi⟩

end Negation
end DimensionGrowth.Fourier
