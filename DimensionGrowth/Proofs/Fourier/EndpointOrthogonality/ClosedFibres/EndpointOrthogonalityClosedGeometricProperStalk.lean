/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityProperComparisonUnderlying
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedGeometricCompactModel
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityStandardLineStalkDetection

/-! Only comparisons over geometric points are required to pass from the
actual fibres of a proper compactification to the global higher stalks. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}
variable {X S : Scheme.{0}} (p : X ⟶ S) {Λ : Type} [CommRing Λ]
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
local notation "M" => ModuleCat.{0} Λ
local notation "U" => forget₂ M Ab
local notation "Φ" => Scheme.pointSmallEtale s
local notation "Ψ" => Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))
local notation "a" => pullback.fst p s
local notation "b" => pullback.snd p s

/-- An individual instance of Tag 095T over a geometric point identifies
the original additive stalk with the actual cohomology stalk on the fibre. -/
@[no_expose] def geometricStalk_of_largeComparison (d : ℕ)
    (cmp : largeAbelianProperComparison p s (a) (b) F d) :
    (U).obj ((Φ).sheafFiber.obj (((push p Λ).rightDerived d).obj F)) ≅
      (U).obj ((Ψ).sheafFiber.obj (((push (b) Λ).rightDerived d).obj
        ((arithmeticPullback (a) M).obj F))) := by
  let q := arithmeticPointStalkIso («A» := Ab) (𝟙 (Spec (.of Ω))) s s (Category.id_comp _)
  exact (((Φ).sheafFiberCompIso (U)).app _).symm ≪≫ (q.app _).symm ≪≫
    (Ψ).sheafFiber.mapIso (moduleHigherUnderlying_of_largeComparison p s (a) (b) F d cmp) ≪≫
    ((Ψ).sheafFiberCompIso (U)).app _

/-- Algebraically closed parameters detect vanishing for the original
module sheaf on the whole parameter scheme. -/
theorem closedHigher_zero_of_algClosedStalks {S : Scheme.{0}} {Λ : Type} [CommRing Λ]
    (H : Sheaf S.smallEtaleTopology (ModuleCat.{0} Λ))
    (z : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S),
      IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj H)) : IsZero H := by
  let o (y : S) := AlgebraicClosure (S.residueField y)
  let s (y : S) : Spec (.of (o y)) ⟶ S := (Scheme.SpecToEquivOfField (o y) S).symm
    ⟨y,CommRingCat.ofHom (algebraMap (S.residueField y) (o y))⟩
  have pts := Scheme.isConservative_pointSmallEtale s (by
    ext y
    simp only [Set.mem_iUnion,Set.mem_range,Set.mem_univ,iff_true]
    exact ⟨y,default,by simp [s,Scheme.SpecToEquivOfField]⟩)
  apply ((pts.jointlyReflectIsomorphisms (ModuleCat.{0} Λ)).isZero_iff).mpr
  rintro ⟨_,⟨y⟩⟩
  exact z (o y) (s y)

end DimensionGrowth.EndpointOrthogonality
