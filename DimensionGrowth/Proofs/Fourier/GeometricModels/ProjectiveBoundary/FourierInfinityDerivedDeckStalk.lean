/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityFiniteDeckStalk
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteDerivedDeck
import all DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityFiniteDeckStalk

/-! In the nonzero frequency chart of Katz–Laumon, Lemma 2.4.2,
each Cartesian deck action on the finite derived direct image induces
the identity on every cohomology stalk over the boundary. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EtaleCompactSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
variable {A : Type} [CommRing A] [IsDomain A] (p e : ℕ) [Fact p.Prime] [CharP A p] (hq : 2 ≤ p^e) (ξ : A)
local notation "R" => InfinityFrequencyRing A
local notation "T" => InfinityVariableFiniteRing (p^e) ξ
local notation "π" => Spec.algebraMap (R) (T)
local notation "b" => Spec.algebraMap A (T)
local notation "r" => algebraMap A (R) ξ
local notation "y" => infinityOrdinaryFrequency A
local instance : IsDomain (InfinityFrequencyRing A) := Localization.Away.isDomain Polynomial.X_ne_zero
variable (Λ : Type) [CommRing Λ] (N : ℕ) (pos : 0 < N) (unit : IsUnit (N : A)) (van : (N : Λ) = 0)
    {U V : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [QuasiCompact j] [QuasiSeparated j]
    (i : V ⟶ Spec (.of (InfinityVariableFiniteRing (p^e) ξ))) (v : V ⟶ U) (sq : IsPullback i v (Spec.algebraMap A (InfinityVariableFiniteRing (p^e) ξ)) j)
    (K : DerivedCategory (EtaleModules.{0,0} Λ U)) (l : ℤ) (lo : K.IsGE l) (n : ℤ)
local notation "M" => ModuleCat.{1} Λ
local notation "H" X:arg => DerivedCategory.homologyFunctor (EtaleModules.{0,0} Λ X) n
local notation "pf" f:arg => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ f
local notation "pb" f:arg => etaleModuleDerivedInverseImageGeneral.{0,0} Λ f
local notation "low" => (H (Spec (.of A))).obj ((pf j).obj K)
local notation "high" => (H (Spec (.of (T)))).obj ((pf i).obj ((pb v).obj K))
local notation "D" => Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} Λ (π)
variable (c : A) (hc : c^(p^e) = c)
local notation "a" => infinityVariableDeck p e hq ξ c hc
local notation "hb" => infinityVariableDeck_over p e hq ξ c hc
local notation "hπ" => infinityVariableDeck_over_frequency p e hq ξ c hc


local notation "up" => (pf i).obj ((pb v).obj K)
local notation "deckD" => cartesianDeckDirectImage Λ j (b) i v sq (a) (hb) K

omit [CharP A p] in
private theorem chartFinite : IsFinite (π) := by
  have : Module.Finite (R) (T) := Module.Finite.of_basis (infinityFiniteBasis (p^e) (r) (y) (pow_pos (Fact.out : Nat.Prime p).pos _))
  exact (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap (R) (T)))).mpr
    (RingHom.finite_algebraMap.mpr inferInstance)

/-- The derived endomorphism before taking cohomology or passing to
a geometric fibre. -/
def infinityCartesianDerivedDeck : (pf (π)).obj (up) ⟶ (pf (π)).obj (up) := by
  have := chartFinite p e ξ
  exact finiteDerivedDeckAction Λ (π) (a) (hπ) (up) (deckD)

variable (z : GeometricPoint (Spec (CommRingCat.of (InfinityFrequencyRing A))))
    (zero : (Spec.preimage z.hom).hom (algebraMap A (InfinityFrequencyRing A) ξ) = 0)
local notation "pt" => (Scheme.pointSmallEtale z.hom).sheafFiber (A := M)
local notation "act" => infinityCartesianDerivedDeck p e hq ξ Λ j i v sq K
local notation "HY" => H (Spec (.of (R)))

include zero pos unit van lo in
/-- Every geometric translation on the finite derived direct image fixes
the boundary cohomology stalk, in every integer degree. -/
theorem infinityCartesianDerivedDeck_stalk : (pt).map ((HY).map ((act) c hc)) = 𝟙 _ := by
  have := chartFinite p e ξ
  let cmp := (HY).mapIso ((finiteDerivedDirectImageIso Λ (π)).app (up)) ≪≫
    ((D).mapDerivedCategoryHomologyFunctorIso n).app (up)
  let d₀ := infinityCartesianFiniteDeck p e hq ξ Λ j i v sq K n c hc
  have h : (HY).map ((act) c hc) ≫ cmp.hom = cmp.hom ≫ d₀ :=
    finiteDerivedDeckAction_cohomology Λ (π) (a) (hπ) (up) (deckD) n
  have fixed : (pt).map d₀ = 𝟙 _ := infinityCartesianFiniteDeck_stalk p e hq ξ Λ N pos unit van j i v sq K l lo n c hc z zero
  apply (cancel_mono ((pt).mapIso cmp).hom).mp
  change (pt).map _ ≫ (pt).map cmp.hom = 𝟙 _ ≫ (pt).map cmp.hom
  rw [← (pt).map_comp,h,(pt).map_comp,fixed]
  exact (Category.comp_id ((pt).map cmp.hom)).trans (Category.id_comp _).symm

include zero pos unit van lo in
/-- The character-weighted action on the derived direct-image stalk is
zero whenever the coefficients of the character sum to zero. -/
theorem infinityCartesianDerivedDeck_characterSum {k : Type} [Field k] [Fintype k] [Algebra k A]
    (split : ∀ t : k, t^(p^e) = t) (ψ : AddChar k Λ) (hψ : ∑ t : k, ψ t = 0)
    (w : (pt).obj ((HY).obj ((pf (π)).obj (up)))) :
    ∑ t : k, ψ t • ((pt).map ((HY).map ((act) (algebraMap k A t) (by rw [← map_pow,split])))) w = 0 := by
  simp only [infinityCartesianDerivedDeck_stalk p e hq ξ Λ N pos unit van j i v sq K l lo n _ _ z zero,
    ModuleCat.id_apply]
  rw [← Finset.sum_smul,hψ,zero_smul]

end DimensionGrowth.Fourier
