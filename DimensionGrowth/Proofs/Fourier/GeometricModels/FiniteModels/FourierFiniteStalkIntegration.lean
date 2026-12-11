/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierSpaceOrientation
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.AffineLineTopCompactSupportCard
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.RelativeAffineLineCompactSupport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.AffineLineTopDirectImageRankOne

/-! Relative compact integration with finite stalks, including coefficient
modules which are not free. The stalk orders are retained over the given base. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable (k Λ : Type) [Field k] [Fintype k] [CommRing Λ] [Finite Λ]
local notation "I" b => etaleModuleInverseImage.{0,0} Λ b
local notation "D" b => etaleModuleDerivedInverseImagePlus.{0,0} Λ b
local notation "line" => affineLineStructureMap k
local notation "S" q => DerivedCategory.Plus.singleFunctor _ q
local notation "H" q => DerivedCategory.Plus.homologyFunctor _ q
local notation "sections" Ω => etaleModuleGlobalSections.{0,0} Λ (Spec (.of Ω))

/-- Compact integration of a pulled-back sheaf on a Cartesian affine line
produces a single sheaf in degree two. At each geometric point its order is
the order of the original stalk, for arbitrary finite coefficient modules. -/
theorem relativeLine_finiteStalks (unit : IsUnit (Fintype.card k : Λ))
    (j : CompactificationOf (Over.mk (affineLineStructureMap k))) {W V : Scheme.{0}}
    (base : W ⟶ Spec (.of k)) {t : V ⟶ Spec (.of (Polynomial k))} {p : V ⟶ W}
    (sq : IsPullback t p (line) base) (M : EtaleModules.{0,0} Λ W)
    (fin : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (w : Spec (.of Ω) ⟶ W),
      Finite ((sections Ω).obj ((I w).obj M))) :
    ∃ N : EtaleModules.{0,0} Λ W,
      Nonempty ((derivedLowerShriek.{0,0} p (j.baseChange sq) Λ).obj ((S 0).obj ((I p).obj M)) ≅ (S 2).obj N) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (w : Spec (.of Ω) ⟶ W),
        Nat.card ((sections Ω).obj ((I w).obj N)) = Nat.card ((sections Ω).obj ((I w).obj M)) := by
  let K := (derivedLowerShriek.{0,0} p (j.baseChange sq) Λ).obj ((S 0).obj ((I p).obj M))
  have van := isZero_homology_derivedLowerShriek_inverseImage_affineLine k Λ unit j base sq M fin
  have : K.IsGE 2 := (DerivedCategory.Plus.isGE_iff ..).mpr fun q h ↦ van q (by omega)
  have : K.IsLE 2 := (DerivedCategory.Plus.isLE_iff ..).mpr fun q h ↦ van q (by omega)
  obtain ⟨N,⟨e⟩⟩ := DerivedCategory.Plus.exists_iso_singleFunctor_obj_of_isGE_of_isLE K 2
  refine ⟨N, ⟨e⟩, ?_⟩
  intro Ω _ _ w
  let Γ := sections Ω
  let A := Γ.obj ((I w).obj M)
  have : Finite A := fin Ω w
  let : Algebra k Ω := (Spec.preimage (w ≫ base)).hom.toAlgebra
  have hw : w ≫ base = Stacks.Frobenius.specAlgebraMap k Ω := (Spec.map_preimage _).symm
  have : LocallyOfFiniteType (line) := locallyOfFiniteType_specPolynomial k
  let C := (affineLineConstantSheaf k Λ).obj A
  let K₀ := (derivedLowerShriek.{0,0} (line) j Λ).obj ((S 0).obj C)
  let a : N ≅ (H 2).obj K := ((DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso 2).app N).symm ≪≫
    (H 2).mapIso e.symm
  let b := (nonempty_inverseImage_homology_derivedLowerShriek_affineLine_iso k Λ j base sq M w 2).some
  let v := Stacks.Frobenius.specAlgebraMap k Ω
  let c : (I (w ≫ base)).obj ((H 2).obj K₀) ≅ (I v).obj ((H 2).obj K₀) := eqToIso (by rw [hw])
  let iso := Γ.mapIso ((I w).mapIso a ≪≫ b ≪≫ c ≪≫ etaleModuleInverseImageHomologyIso Λ v K₀ 2) ≪≫
    (etaleModuleDerivedGlobalSectionsHomologyIsoOfIsSepClosed Ω Λ _ 2).symm ≪≫
    derivedLowerShriekSingleStalkIso Λ (line) j Ω C 2
  exact (Nat.card_congr iso.toLinearEquiv.toEquiv).trans
    (natCard_compactSupportSheafCohomology_two_constantSheaf_affineLine k Λ Ω unit j A)


variable (A : Type) [CommRing A] [Algebra k A]
local notation "proj" m => Spec.map (CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial (Fin m) A))

/-- Relative affine m-space integrates a sheaf with finite geometric stalks
into degree 2m. Every surviving stalk has the original cardinality. -/
theorem vectorSpace_finiteStalks
    (unit : IsUnit (Fintype.card k : Λ))
    (jl : CompactificationOf (Over.mk (affineLineStructureMap k))) (m : ℕ)
    (j : CompactificationOf (Over.mk (proj m))) (M : EtaleModules.{0,0} Λ (Spec (.of A)))
    (fin : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (w : Spec (.of Ω) ⟶ Spec (.of A)),
      Finite ((sections Ω).obj ((I w).obj M))) :
    ∃ N : EtaleModules.{0,0} Λ (Spec (.of A)),
      Nonempty ((derivedLowerShriek.{0,0} (proj m) j Λ).obj ((S 0).obj ((I (proj m)).obj M)) ≅
        (S (2*(m:ℤ))).obj N) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (w : Spec (.of Ω) ⟶ Spec (.of A)),
        Nat.card ((sections Ω).obj ((I w).obj N)) = Nat.card ((sections Ω).obj ((I w).obj M)) := by
  induction m generalizing M with
  | zero =>
    exact ⟨M, by simpa using isoProjection_single Λ (proj 0) j M, fun _ _ _ _ ↦ rfl⟩
  | succ m ih =>
    let πA := Spec.algebraMap k A
    let p := proj m
    let l := pullback.snd (line) πA
    let sq := IsPullback.of_hasPullback (line) πA
    obtain ⟨g,t,outer,comp⟩ := vectorSuccessor_line k A m
    let a := sq.lift t (g ≫ p) (by rw [outer.w, Category.assoc])
    have cart : IsPullback a g l p := outer.of_right' sq
    have : LocallyOfFiniteType (line) := locallyOfFiniteType_specPolynomial k
    have : LocallyOfFiniteType l := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sq inferInstance
    have : IsSeparated l := MorphismProperty.of_isPullback (P := @IsSeparated) sq inferInstance
    have : QuasiCompact l := MorphismProperty.of_isPullback (P := @QuasiCompact) sq inferInstance
    have : LocallyOfFiniteType g := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) cart inferInstance
    have : IsSeparated g := MorphismProperty.of_isPullback (P := @IsSeparated) cart inferInstance
    have : LocallyOfFiniteType p := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
    have : QuasiCompact p := quasiCompact_of_compactSpace p
    let jp : CompactificationOf (Over.mk p) := IsCofiltered.nonempty.some
    let j₁ := jl.baseChange sq
    let jg := j₁.baseChange cart
    let R := derivedLowerShriek.{0,0} p jp Λ
    let G := derivedLowerShriek.{0,0} g jg Λ
    let L := (S 0).obj ((I l).obj M)
    let K := (S 0).obj ((I (proj (m+1))).obj M)
    obtain ⟨M₁,⟨lineIso⟩,card₁⟩ := relativeLine_finiteStalks k Λ unit jl πA sq M fin
    have finite₁ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (w : Spec (.of Ω) ⟶ Spec (.of A)) :
        Finite ((sections Ω).obj ((I w).obj M₁)) := by
      have := fin Ω w
      exact Nat.finite_of_card_ne_zero ((card₁ Ω w).trans_ne Nat.card_pos.ne')
    obtain ⟨N,⟨spaceIso⟩,cardN⟩ := ih jp M₁ finite₁
    let source : (I (proj (m+1))).obj M ≅ (I a).obj ((I l).obj M) :=
      eqToIso (congrArg (fun f ↦ (I f).obj M) (comp.symm.trans cart.w.symm)) ≪≫ (etaleModuleInverseImageCompIso Λ a l).app M
    let liftK : K ≅ (D a).obj L := (S 0).mapIso source ≪≫
      ((Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle (I a) 0).app _).symm
    let restr : G.obj K ≅ (S 2).obj ((I p).obj M₁) := G.mapIso liftK ≪≫
      ((isoOfIsTorsionPlusι (derivedLowerShriekBaseChangeIso Λ cart j₁)).app L).symm ≪≫
      (D p).mapIso lineIso ≪≫ (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle (I p) 2).app M₁
    let shift := ((DerivedCategory.Plus.singleFunctors _).shiftIso (-2) 2 0 (by omega)).app ((I p).obj M₁)
    let last := ((DerivedCategory.Plus.singleFunctors _).shiftIso (-2) (2*((m+1:ℕ):ℤ)) (2*(m:ℤ)) (by push_cast; omega)).app N
    have compose (f) (hf : f = g ≫ p) (jf : CompactificationOf (Over.mk f)) :
        (derivedLowerShriek.{0,0} f jf Λ).obj K ≅ R.obj (G.obj K) := by
      subst f
      exact (isoOfIsTorsionPlusι (derivedLowerShriekCompIso Λ g p jg jp jf)).app K
    refine ⟨N,⟨compose _ comp.symm j ≪≫ R.mapIso (restr ≪≫ shift.symm) ≪≫
      (R.commShiftIso (-2:ℤ)).app _ ≪≫ (shiftFunctor _ (-2:ℤ)).mapIso spaceIso ≪≫ last⟩,?_⟩
    exact fun Ω _ _ w ↦ (cardN Ω w).trans (card₁ Ω w)

end DimensionGrowth.Fourier
