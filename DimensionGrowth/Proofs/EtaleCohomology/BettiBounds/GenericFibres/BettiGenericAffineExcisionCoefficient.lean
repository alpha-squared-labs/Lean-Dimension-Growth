/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.PropertyAPushforward
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicVanishingAbsolute
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ModuleProperVanishing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ModuleBaseChangeMap
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.MethodeDeLa.PrimeToEllDictionary
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.BaseChangeCondition
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedUpperShriekAffineEtale

/-! Affine excision for the compact open-complement term of weak Lefschetz.
An exchange isomorphism of abelian complexes on the compactification suffices
for vanishing of the actual compact direct image with finite module coefficients. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph.GenericFlag
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local instance (Y : Scheme.{0}) : HasExt.{1} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{1}) := by
  have := Sheaf.locallySmall_of_small.{1,1,0,1,2} Y.smallEtaleTopology AddCommGrpCat.{1}
  have := Sheaf.enoughInjectives_of_small.{1,1,0,1,2} Y.smallEtaleTopology AddCommGrpCat.{1}
  exact CategoryTheory.hasExt_of_enoughInjectives.{1} _

local notation "M" Λ:arg Y:arg => EtaleModules.{0,0} Λ Y
local notation "S" => DerivedCategory.Plus.singleFunctor _ (0:ℤ)
local notation "D" Λ:arg f:arg => etaleModuleDerivedDirectImage.{0,0} Λ f
local notation "E" Λ:arg f:arg => etaleModuleExtensionByZero.{0,0} Λ f
local notation "U" Λ:arg T:arg => etaleModuleForgetAb.{0,0} Λ T
local notation "H" q:arg => DerivedCategory.Plus.homologyFunctor _ q
local notation "A" f:arg => (smallEtalePushforwardAb f).rightDerivedFunctorPlus
local notation "B" f:arg => (extensionByZero.{0,0} f).mapDerivedCategoryPlus

/-- The cohomological-dimension bound for all abelian sheaves of binary exponent. -/
abbrev binarySheafBound (W : Scheme.{0}) (a d : ℕ) : Prop :=
  ∀ F : Sheaf W.smallEtaleTopology AddCommGrpCat.{1}, 2^a • 𝟙 F = 0 → ∀ q : ℕ, d < q → Subsingleton (Sheaf.H.{1} F q)

/-- A sheaf of modules over the residue ring is killed by its modulus,
in particular after extension by zero on the affine complement. -/
theorem finiteModule_underlying_annihilator {W : Scheme.{0}} (N : ℕ) (G : M (ZMod N) W) :
    N • 𝟙 ((U (ZMod N) W).obj G) = 0 := by
  apply (sheafToPresheaf W.smallEtaleTopology AddCommGrpCat.{1}).map_injective
  ext V x
  change G.obj.obj V at x
  change N • x = 0
  rw [← Nat.cast_smul_eq_nsmul (ZMod N),ZMod.natCast_self,zero_smul]

/-- Over a separably closed field, the Artin bound on the underlying
abelian sheaves implies the same bound for the module-valued direct image. -/
theorem isZero_affine_directImage {k : Type} [Field k] [IsSepClosed k] {W : Scheme.{0}}
    (g : W ⟶ Spec (.of k)) (a d : ℕ) (bound : binarySheafBound W a d)
    (G : M (ZMod (2^a)) W) (m : ℕ) (high : d < m) :
    IsZero ((H (m:ℤ)).obj ((D (ZMod (2^a)) g).obj ((S).obj G))) := by
  let R := ZMod (2^a)
  let T := Spec (.of k)
  let Γ := etaleModuleGlobalSections.{0,0} R T
  have : HasLimitsOfSize.{0,0} (ModuleCat.{1} R) := ModuleCat.hasLimitsOfSize.{0,0,1}
  have : HasSheafify T.smallEtaleTopology (ModuleCat.{1} R) := hasSheafifyEtale.{0,0} T R
  have := isEquivalence_globalSections_of_isSepClosed k (ModuleCat.{1} R)
  let K := (D R g).obj ((S).obj G)
  let e := (Stacks.DerivedFunctor.exactRightDerivedPlusHomologyIso Γ (m:ℤ)).app K
  have z := isZero_homology_derivedDirectImageSections_of_subsingleton_sheafH R g G m
    (bound _ (finiteModule_underlying_annihilator _ G) m high)
  have h := z.of_iso e.symm
  apply (IsZero.iff_id_eq_zero _).2
  apply Γ.map_injective
  exact h.eq_of_src _ _

/-- On bounded-below complexes, the abelian model of the exact module
extension by zero agrees with the abelian extension by zero. -/
def forget_compactExtension {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j]
    (Λ : Type) [CommRing Λ] (K : DerivedCategory.Plus (M Λ X)) :
    (U Λ P).mapDerivedCategoryPlus.obj ((etaleModuleDerivedExtensionByZero.{0,0} Λ j).obj K) ≅
      (B j).obj ((U Λ X).mapDerivedCategoryPlus.obj K) :=
  (U Λ P).mapDerivedCategoryPlus.mapIso
    (((E Λ j).rightDerivedFunctorPlusIsoMapDerivedCategoryPlus).app K) ≪≫
    DerivedCategory.Plus.ι.preimageIso ((etaleModuleExtensionByZeroMapDerivedCategoryForgetIso Λ j).app K.obj)

/-- A reverse open exchange at the level of abelian sheaves implies the
vanishing needed by the compact Gysin map at all degrees above the
cohomological dimension of the affine complement. -/
theorem affineExcision_of_reverseExchange {k : Type} [Field k] [IsSepClosed k] {X V W : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) (c : CompactificationOf (Over.mk f)) (b : V ⟶ X)
    (h : W ⟶ c.space) (t : V ⟶ W) [IsOpenImmersion t] (a d : ℕ)
    (bound : binarySheafBound W a d) (L : M (ZMod (2^a)) V)
    (exchange : (B c.immersion).obj ((A b).obj ((S).obj ((U (ZMod (2^a)) V).obj L))) ≅
      (A h).obj ((S).obj ((extensionByZero.{0,0} t).obj ((U (ZMod (2^a)) V).obj L))))
    (m : ℕ) (high : d < m) :
    IsZero ((H (m:ℤ)).obj ((derivedLowerShriek.{0,0} f c (ZMod (2^a))).obj
      ((D (ZMod (2^a)) b).obj ((S).obj L)))) := by
  let Λ := ZMod (2^a)
  let T := Spec (.of k)
  let G := (E Λ t).obj L
  let K := (D Λ b).obj ((S).obj L)
  let F := (derivedLowerShriek.{0,0} f c Λ).obj K
  let N := (D Λ (h ≫ c.toBase)).obj ((S).obj G)
  let eb := (etaleModuleDerivedDirectImageForgetIso Λ b).app ((S).obj L) ≪≫
    (A b).mapIso (etaleModuleForgetPlusSingleIso Λ V 0 L)
  let et := (etaleModuleForgetPlusSingleIso Λ W 0 G) ≪≫
    (S).mapIso (asIso ((etaleModuleExtensionByZeroForget Λ t).app L)).symm
  let eh := (etaleModuleDerivedDirectImageForgetIso Λ h).app ((S).obj G) ≪≫ (A h).mapIso et
  let spatial := forget_compactExtension c.immersion Λ K ≪≫ (B c.immersion).mapIso eb ≪≫ exchange ≪≫ eh.symm
  let u := (U Λ T).mapDerivedCategoryPlus
  let e : u.obj F ≅ u.obj N :=
    (etaleModuleDerivedDirectImageForgetIso Λ c.toBase).app _ ≪≫
      (A c.toBase).mapIso spatial ≪≫ ((etaleModuleDerivedDirectImageForgetIso Λ c.toBase).app _).symm ≪≫
      u.mapIso ((etaleModuleDerivedDirectImageComp Λ h c.toBase _ rfl).app ((S).obj G)).symm
  have z := isZero_affine_directImage (h ≫ c.toBase) a d bound G m high
  let isoH := (etaleModuleForgetPlusHomologyIso Λ T F (m:ℤ)).symm ≪≫
    (H (m:ℤ)).mapIso e ≪≫ etaleModuleForgetPlusHomologyIso Λ T N (m:ℤ)
  have hu := ((U Λ T).map_isZero z).of_iso isoH
  apply (IsZero.iff_id_eq_zero _).2
  apply (U Λ T).map_injective
  exact hu.eq_of_src _ _

end DimensionGrowth.BettiPhaseGraph.GenericFlag
