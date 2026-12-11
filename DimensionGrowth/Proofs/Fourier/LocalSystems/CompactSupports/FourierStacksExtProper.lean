/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierStacksExtComparison
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Cohomology.FourierCurveModelCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtalePermutationScalarSections
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGenericBrauerFieldPoints

/-! For a proper interior, any ambient compactification computes the ordinary
cohomology of the interior in every degree. This gives the dimension-zero
case of the finite-coefficient top group over any field. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def extIdentity (Z : Scheme.{0}) (R : Type) [CommRing R] :
    extensionByZero (𝟙 Z) R ≅ 𝟭 _ := by
  let e : openSite (𝟙 Z) ≅ 𝟭 Z.Etale := NatIso.ofComponents (fun V ↦
    MorphismProperty.Over.isoMk (Iso.refl V.left) (by
      change 𝟙 V.left ≫ V.hom = V.hom ≫ 𝟙 Z
      simp)) (fun f ↦ by
      apply (Scheme.Etale.forget Z ⋙ Over.forget Z).map_injective
      exact (Category.comp_id _).trans (Category.id_comp _).symm)
  let w := Functor.sheafPushforwardContinuousId' e (ModuleCat.{0} R) Z.smallEtaleTopology
  exact Adjunction.leftAdjointUniq (extensionByZeroAdjunction (R := R) (𝟙 Z))
    (Adjunction.id.ofNatIsoRight w.symm)

/-- If the open interior is proper over the base, the extension by zero on
any compactification has the ordinary cohomology of that interior. -/
def fourierCompactCohomologyOfProper {Z S : Scheme.{0}} {p : Z ⟶ S} [IsProper p]
    (M : CompactificationOf (Over.mk p)) {R : Type} [CommRing R]
    (F : Sheaf Z.smallEtaleTopology (ModuleCat.{0} R)) (d : ℕ) :
    compactCohomology M.immersion F d ≃+
      Sheaf.H.{0} ((sheafCompose Z.smallEtaleTopology (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})).obj F) d := by
  have : IsProper (M.immersion ≫ M.toBase) := M.obj.hom.w.symm ▸ ‹IsProper p›
  have : IsProper M.immersion := IsProper.of_comp M.immersion M.toBase
  have : IsClosedImmersion M.immersion :=
    IsClosedImmersion.of_isPreimmersion _ M.immersion.isClosedMap.isClosed_range
  have sq : IsPullback (𝟙 Z) (𝟙 Z) M.immersion M.immersion :=
    IsPullback.of_horiz_isIso_mono ⟨rfl⟩
  let H := sheafCompose Z.smallEtaleTopology (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}) ⋙
    Sheaf.functorH.{0} Z.smallEtaleTopology d
  exact (sharedOpen_compactCohomology (𝟙 Z) M.immersion M.immersion sq F d).trans
    (H.mapIso ((extIdentity Z R).app F)).addCommGroupIsoToAddEquiv

/-- The finite-coefficient Stacks Ext groups of a proper variety are
independent of the chosen compactification in all degrees. -/
def fourierStacksExtProperModels {Z S : Scheme.{0}} {p : Z ⟶ S} [IsProper p]
    (M N : CompactificationOf (Over.mk p)) (R : Type) [CommRing R] (d : ℕ) :
    fourierStacksConstantCompactExt M.immersion R d ≃+ fourierStacksConstantCompactExt N.immersion R d := by
  let F := (constantSheaf Z.smallEtaleTopology (ModuleCat.{0} R)).obj (ModuleCat.of R R)
  let cmp (L : CompactificationOf (Over.mk p)) :=
    (fourierStacksConstantCompactEquiv L.immersion R d).trans (fourierStacksConstantCompactExtEquiv L.immersion R d)
  exact (cmp M).symm.trans ((fourierCompactCohomologyOfProper M F d).trans
    ((fourierCompactCohomologyOfProper N F d).symm.trans (cmp N)))

/-- In dimension zero a smooth noetherian variety is finite over the base
field. On an irreducible such variety its global constant sections are the
coefficient group, for every compactification and every binary precision. -/
theorem fourierStacksExtTopDegree_zero (K : Type) [Field K] : FourierStacksExtTopDegree K 0 := by
  intro Z p _ _ _ M n
  have : Etale p := (Etale.iff_smoothOfRelativeDimension_zero p).mpr inferInstance
  have : LocallyQuasiFinite p := EtaleField.etaleQuasiFinite p
  have : IsFinite p := IsFinite.of_locallyQuasiFinite p
  let R := ZMod (2^n)
  let N := ModuleCat.of R R
  let F := (constantSheaf Z.smallEtaleTopology (ModuleCat.{0} R)).obj N
  let A := sheafCompose Z.smallEtaleTopology (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})
  let t : IsTerminal (baseObject Z) := IsTerminal.ofUniqueHom (fun V ↦ toBase V) (fun _ h ↦ eq_toBase h)
  let η := toSheafify Z.smallEtaleTopology ((Functor.const Z.Etaleᵒᵖ).obj N)
  let s := η.app (op (baseObject Z))
  have : IrreducibleSpace (baseObject Z).left := inferInstanceAs (IrreducibleSpace Z)
  have inj : Function.Injective s :=
    Presheaf.injective_app_of_isLocallyInjective_const Z.smallEtaleTopology η
      ((bot_not_cover_iff (baseObject Z)).mpr inferInstance)
  let sec := (LinearEquiv.ofBijective s.hom ⟨inj,constantSection_surjective_of_irreducible N (baseObject Z)⟩).toAddEquiv
  exact ⟨(fourierStacksConstantCompactExtEquiv M.immersion R 0).symm.trans
    ((fourierStacksConstantCompactEquiv M.immersion R 0).symm.trans
      ((fourierCompactCohomologyOfProper M F 0).trans ((Sheaf.H.equiv₀ (A.obj F) t).trans sec.symm)))⟩

end DimensionGrowth
