/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactDiagramConcentration
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierClosedTower
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.Boundedness
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportCompactificationIndependence

/-! Pass from a comparison in the sole surviving relative degree to
a comparison of absolute compact cohomology diagrams. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open EndpointOrthogonality
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 200000
local notation "Mod" R:arg X:arg => EtaleModules.{0,0} R X
local notation "single" d:arg => DerivedCategory.Plus.singleFunctor _ d
local notation "shr" R:arg f:arg j:arg => derivedLowerShriek.{0,0} f j R

/-- Relative concentration of an entire diagram of compact images. -/
@[no_expose] def multiplierDerivedTowerOfTop {J : Type*} [Category* J] (R : Type) [CommRing R]
    {X S : Scheme.{0}} (p : X ⟶ S) (j : CompactificationOf (Over.mk p)) (T : J ⥤ Mod R X)
    (d : ℕ) (G : J ⥤ Mod R S) (top : T ⋙ lowerShriekHomology R p j d ≅ G)
    (off : ∀ n : ℕ, n ≠ d → ∀ v, IsZero ((lowerShriekHomology R p j n).obj (T.obj v))) :
    T ⋙ single (0:ℤ) ⋙ shr R p j ≅ G ⋙ single (d:ℤ) := by
  let K := T ⋙ single (0:ℤ) ⋙ shr R p j
  let H := DerivedCategory.Plus.homologyFunctor (Mod R S) (d:ℤ)
  let t : K ⋙ H ≅ G := Functor.isoWhiskerLeft T (lowerShriekHomologyIsoSingle R p j d).symm ≪≫ top
  apply EndpointOrthogonality.singleDiagramIso K d G _ t
  intro v
  have vanish (m : ℤ) (hm : m ≠ (d:ℤ)) :
      IsZero ((DerivedCategory.homologyFunctor (Mod R S) m).obj (DerivedCategory.Plus.ι.obj (K.obj v))) := by
    cases m with
    | negSucc n =>
      have : (K.obj v).IsGE 0 := isGE_derivedLowerShriek_obj R p j ((single (0:ℤ)).obj (T.obj v)) 0
      exact DerivedCategory.Plus.isZero_homology_of_isGE (K.obj v) 0 _ (by omega)
    | ofNat n =>
      exact (off n (fun h ↦ hm (congrArg Int.ofNat h)) v).of_iso ((lowerShriekHomologyIsoSingle R p j n).app _).symm
  obtain ⟨e⟩ := DerivedCategory.nonempty_iso_singleFunctor_homologyFunctor_of_isZero
    (DerivedCategory.Plus.ι.obj (K.obj v)) d vanish
  exact ⟨DerivedCategory.TStructure.t.plus.fullyFaithfulι.preimageIso
    (e ≪≫ (DerivedCategory.singleFunctor (Mod R S) d).mapIso (t.app v) ≪≫
      ((DerivedCategory.Plus.singleFunctorιIso (Mod R S) d).app _).symm)⟩

/-- A scalar quotient of positive modulus, in any single degree, has torsion cohomology. -/
theorem torsionSingle_of_scalarReduction {R : Type} [CommRing R] {X : Scheme.{0}}
    {F G : Mod R X} {p : F ⟶ G} {a : ℕ} (q : IsScalarQuotient p a) (ha : 0 < a) (d : ℤ) :
    isTorsionPlus.{0,0} R X ((single d).obj G) := by
  have : Epi p := q.epi
  have ann : a • 𝟙 G = 0 := (cancel_epi p).mp (by
    simpa only [Preadditive.comp_nsmul,Category.comp_id,comp_zero] using
      (show a • p = 0 by simpa only [Preadditive.nsmul_comp,Category.id_comp] using q.zero))
  have tors := isTorsionEtaleModule_of_nsmul_id_eq_zero_typeZero G a ha ann
  intro z
  by_cases eq : z = d
  · subst z
    exact IsTorsionEtaleModule.of_iso R X
      ((DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := Mod R X) d).app G).symm tors
  · apply isTorsionEtaleModule_of_isZero R X
    change IsZero ((DerivedCategory.homologyFunctor _ z).obj ((DerivedCategory.singleFunctor _ d).obj G))
    rcases lt_or_gt_of_ne eq with lt | gt
    · exact DerivedCategory.isZero_of_isGE _ d z lt
    · exact DerivedCategory.isZero_of_isLE _ d z gt

/-- A relative compact comparison with finite closed support gives an
absolute degree shift compatible with every map of the input diagrams. -/
@[no_expose] def multiplierAbsoluteTowerOfClosed {J : Type*} [Category* J] (R : Type) [CommRing R]
    {X Z S Y : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace S] [QuasiSeparatedSpace S]
    [CompactSpace Y] [QuasiSeparatedSpace Y] (p : X ⟶ S) [IsSeparated p] [LocallyOfFiniteType p]
    (i : Z ⟶ S) [IsFinite i] (g : S ⟶ Y) [IsSeparated g] [LocallyOfFiniteType g]
    (jp : CompactificationOf (Over.mk p)) (jg : CompactificationOf (Over.mk g))
    (jx : CompactificationOf (Over.mk (p ≫ g))) (jz : CompactificationOf (Over.mk (i ≫ g)))
    (T : J ⥤ Mod R X) (V : J ⥤ Mod R Z) (d q : ℤ)
    (ht : ∀ u, isTorsionPlus.{0,0} R X ((single (0:ℤ)).obj (T.obj u)))
    (hv : ∀ u, isTorsionPlus.{0,0} R Z ((single d).obj (V.obj u)))
    (rel : T ⋙ single (0:ℤ) ⋙ shr R p jp ≅ (V ⋙ etaleModuleDirectImage.{0,0} R i) ⋙ single d) :
    T ⋙ multiplierCompactDegree R (p ≫ g) jx (q+d) ≅ V ⋙ multiplierCompactDegree R (i ≫ g) jz q := by
  have : QuasiCompact g := quasiCompact_of_compactSpace _
  let A := (isTorsionPlus.{0,0} R X).lift (T ⋙ single (0:ℤ)) ht
  let B := (isTorsionPlus.{0,0} R Z).lift (V ⋙ single d) hv
  let first := Functor.isoWhiskerLeft A (derivedLowerShriekCompIso R p g jp jg jx)
  let last := Functor.isoWhiskerLeft B (derivedLowerShriekCompDirectImageIsoOfIsFinite R i g jg jz)
  let coh := DerivedCategory.Plus.homologyFunctor (Mod R Y) (q+d)
  let ext := Functor.isoWhiskerLeft V (Stacks.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso
    (etaleModuleDirectImage.{0,0} R i) d)
  exact Functor.isoWhiskerRight (first ≪≫ Functor.isoWhiskerRight (rel ≪≫ ext) (shr R g jg) ≪≫ last.symm) coh ≪≫
    Functor.isoWhiskerLeft V (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso (shr R (i ≫ g) jz) q d)

open EllipticArtinSchreier Stacks.ArtinSchreier
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin L)).obj (cover L (Polynomial L) Polynomial.X))
    (j₀ : CompactificationOf (Over.mk (affineLineStructureMap L))) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] (S : CommAlgCat.{0} L) (v : Ω →ₐ[L] S)
    (r : ℕ) (a : Fin r → S) (b : S)
local notation "O" => ↥(characterOrder ι ψ)
local notation "A" => ↥(multiplierRing S r)
local notation "Z" => ↥(multiplierZeroRing r S a)
local notation "π" => multiplierSpec (multiplierGround S r)
local notation "i" => multiplierSpec (multiplierZeroMap r S a)
local notation "g" => multiplierSpec (V := CommAlgCat.of L Ω) v
local notation "liftMod" T:arg => sheafCompose (Spec (CommRingCat.of T)).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
local notation "D" t:arg T:arg => (orderTraceDiagram ι ψ L t ⋙ liftMod T)

include odd in
private theorem orderDiagram_single_torsion {T : Type} [CommRing T] [Nontrivial T] [Algebra L T] (t : T)
    (d : ℤ) (n : ℕᵒᵖ) :
    isTorsionPlus.{0,0} (O) (Spec (.of T)) ((single d).obj ((D t T).obj n)) := by
  let U := liftMod T
  have : PreservesFiniteColimits U := liftModuleFiniteColimits (O) _
  have : U.Additive := ⟨by intros; rfl⟩
  exact torsionSingle_of_scalarReduction (scalarQuotient_map
    (orderPhaseDiagram_scalarQuotient ι ψ L odd t n.unop) U) (pow_pos (by decide) _) d

include B o j₀ odd nt v in
/-- All relative compact complexes are concentrated on the closed phase
diagram in degree twice the number of multipliers. -/
@[no_expose] def projectMultiplierRelativeDerivedTowerIso [Nontrivial (A)] [Nontrivial (Z)]
    [IsNoetherian (Spec (.of (Z)))] (jp : CompactificationOf (Over.mk (π))) :
    D (multiplierLinearPhase r a b) (A) ⋙ single (0:ℤ) ⋙ shr (O) (π) jp ≅
      (D (multiplierZeroMap r S a b) (Z) ⋙ etaleModuleDirectImage.{0,0} (O) (i)) ⋙ single ((2*r : ℕ) : ℤ) := by
  let top := multiplierOrderRelative_towerIso ι ψ L B o j₀ odd nt Ω S v r a b jp
  exact multiplierDerivedTowerOfTop (O) (π) jp _ (2*r) _ top (by
    intro d hd n
    exact multiplierOrderRelative_off ι ψ L B o j₀ odd nt S r a b jp n.unop d hd)

include B o j₀ odd nt in
/-- Katz's multiplier degree shift on the absolute compact cohomology
of both actual additive diagrams, with all precision morphisms. -/
@[no_expose] def projectMultiplierAbsoluteTowerIso [Nontrivial (A)] [Nontrivial (Z)]
    [IsNoetherian (Spec (.of (Z)))] [LocallyOfFiniteType (g)] (q : ℤ)
    (jx : CompactificationOf (Over.mk ((π) ≫ (g)))) (jz : CompactificationOf (Over.mk ((i) ≫ (g)))) :
    D (multiplierLinearPhase r a b) (A) ⋙ multiplierCompactDegree (O) ((π) ≫ (g)) jx (q+2*r) ≅
      D (multiplierZeroMap r S a b) (Z) ⋙ multiplierCompactDegree (O) ((i) ≫ (g)) jz q := by
  have : IsClosedImmersion (i) := IsClosedImmersion.spec_of_surjective _ (multiplierZeroMap_surjective r S a)
  have : LocallyOfFiniteType (π) := multiplierGroundSpec_finiteType r S
  have : QuasiCompact (π) := quasiCompact_of_compactSpace _
  have : QuasiCompact (g) := quasiCompact_of_compactSpace _
  let jp : CompactificationOf (Over.mk (π)) := Nonempty.some IsCofiltered.nonempty
  let jg : CompactificationOf (Over.mk (g)) := Nonempty.some IsCofiltered.nonempty
  let rel := projectMultiplierRelativeDerivedTowerIso ι ψ L B o j₀ odd nt Ω S v r a b jp
  have deg : (2 : ℤ) * (r : ℤ) = ((2*r : ℕ) : ℤ) := by omega
  rw [deg]
  exact multiplierAbsoluteTowerOfClosed (O) (π) (i) (g) jp jg jx jz _ _ _ q
    (orderDiagram_single_torsion ι ψ L odd _ 0) (orderDiagram_single_torsion ι ψ L odd _ _) rel

end DimensionGrowth.BettiPhaseGraph
