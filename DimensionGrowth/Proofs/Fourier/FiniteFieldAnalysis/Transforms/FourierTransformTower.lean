/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierTransformReduction
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierBoundedConstructible
import StacksFrontier.Homology.DerivedCategory.MapHomologyIso
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ChangeOfRings
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportRestrictScalarsComp
import Mathlib.CategoryTheory.Functor.OfSequence

/-! The inverse diagram of normalized Fourier transforms at all positive
precisions, with coefficients restricted to the original integral order. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.ArtinSchreier
  Stacks.DerivedFunctor
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard Limits.comp_preservesFiniteLimits Limits.comp_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000

variable (B : BigEtaleSite.{0}) {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ)
    (ψ : AddChar k ℂ) (m : ℕ)
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
local notation "O" => ↥(characterOrder ι ψ)
local notation "A" a:arg => characterOrderLevel ι ψ (a+1)
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "D" a:arg => DerivedCategory.Plus (EtaleModules.{0,0} (A a) (V))
local notation "Q" a:arg => (Ideal.Quotient.mk _ : (O) →+* (A a))
local notation "red" a:arg => originalOrderReduce ι ψ (Nat.le_succ a)
local notation "res" f:arg => (etaleModuleRestrictScalars f (V)).mapDerivedCategoryPlus
local notation "F" a:arg => normalizedVectorTransform k m (A a) (originalOrderCharacter ι ψ a) B o j

private def commonRestriction (a : ℕ) : res (red a) ⋙ res (Q (a+1)) ≅ res (Q a) :=
  mapDerivedCategoryPlusCompIso _ _ ≪≫ mapDerivedCategoryPlusNatIso
    (etaleModuleRestrictScalarsComp (Q (a+1)) (red a) (Q a) (RingHom.ext fun _ ↦ rfl) (V))

/-- A transition of input complexes induces the transition of their Fourier
integrals, after passage to the common integral coefficient category. -/
def originalOrderFourierTransition (a : ℕ) {X : D (a+1)} {Y : D a}
    (u : X ⟶ (res (red a)).obj Y) :
    (res (Q (a+1))).obj ((F (a+1)).obj X) ⟶ (res (Q a)).obj ((F a).obj Y) :=
  (res (Q (a+1))).map ((F (a+1)).map u ≫
      (originalOrderVectorTransformRestrict B ι ψ m (Nat.le_succ a) o j).hom.app Y) ≫
    (commonRestriction ι ψ m a).hom.app ((F a).obj Y)

/-- For any sequence of complexes and semilinear transition maps, the
normalized transforms form an inverse diagram over the original order. -/
@[expose] def originalOrderFourierTower (M : ∀ a : ℕ, D a)
    (u : ∀ a, M (a+1) ⟶ (res (red a)).obj (M a)) :
    ℕᵒᵖ ⥤ DerivedCategory.Plus (EtaleModules.{0,0} (O) (V)) :=
  Functor.ofOpSequence (X := fun a ↦ (res (Q a)).obj ((F a).obj (M a)))
    fun a ↦ originalOrderFourierTransition B ι ψ m o j a (u a)

/-- Compatible maps of input systems act on the whole Fourier diagram. -/
def originalOrderFourierTowerMap (M N : ∀ a : ℕ, D a)
    (u : ∀ a, M (a+1) ⟶ (res (red a)).obj (M a))
    (v : ∀ a, N (a+1) ⟶ (res (red a)).obj (N a)) (f : ∀ a, M a ⟶ N a)
    (sq : ∀ a, u a ≫ (res (red a)).map (f a) = f (a+1) ≫ v a) :
    originalOrderFourierTower B ι ψ m o j M u ⟶ originalOrderFourierTower B ι ψ m o j N v := by
  refine NatTrans.ofOpSequence (fun a ↦ (res (Q a)).map ((F a).map (f a))) fun a ↦ ?_
  simp only [originalOrderFourierTower,Functor.ofOpSequence_map_homOfLE_succ,originalOrderFourierTransition]
  let C := commonRestriction ι ψ m a
  let E := originalOrderVectorTransformRestrict B ι ψ m (Nat.le_succ a) o j
  let H := res (Q (a+1))
  have c := C.hom.naturality ((F a).map (f a))
  change H.map ((res (red a)).map ((F a).map (f a))) ≫ C.hom.app ((F a).obj (N a)) =
    C.hom.app ((F a).obj (M a)) ≫ (res (Q a)).map ((F a).map (f a)) at c
  have e := E.hom.naturality (f a)
  change (F (a+1)).map ((res (red a)).map (f a)) ≫ E.hom.app (N a) =
    E.hom.app (M a) ≫ (res (red a)).map ((F a).map (f a)) at e
  change (H.map _ ≫ C.hom.app _) ≫ _ = H.map _ ≫ H.map _ ≫ C.hom.app _
  rw [Category.assoc, ← c, ← Category.assoc, ← H.map_comp, ← H.map_comp_assoc]
  apply congrArg (fun z ↦ H.map z ≫ C.hom.app ((F a).obj (N a)))
  change ((F (a+1)).map (u a) ≫ E.hom.app _) ≫ (res (red a)).map ((F a).map (f a)) =
    (F (a+1)).map (f (a+1)) ≫ (F (a+1)).map (v a) ≫ E.hom.app _
  rw [Category.assoc, ← e, ← Category.assoc, ← Functor.map_comp, sq, Functor.map_comp, Category.assoc]

private theorem restrictedIso {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S)
    (onto : Function.Surjective ρ) (X : Scheme.{0}) {U W : DerivedCategory.Plus (EtaleModules.{0,0} S X)}
    (f : U ⟶ W) (hf : IsIso ((etaleModuleRestrictScalars ρ X).mapDerivedCategoryPlus.map f)) : IsIso f := by
  have := moduleCat_restrictScalars_full_of_surjective.{0} ρ onto
  let T := etaleModuleRestrictScalars ρ X
  have h : IsIso (T.mapDerivedCategory.map (DerivedCategory.Plus.ι.map f)) :=
    inferInstanceAs (IsIso (DerivedCategory.Plus.ι.map (T.mapDerivedCategoryPlus.map f)))
  have : IsIso (DerivedCategory.Plus.ι.map f) := by
    rw [DerivedCategory.isIso_iff] at h ⊢
    intro n
    have : IsIso (T.map ((DerivedCategory.homologyFunctor _ n).map (DerivedCategory.Plus.ι.map f))) := by
      rw [StacksDraft.DerivedCategoryHomology.map_homologyFunctor_map]
      have := h n
      infer_instance
    exact isIso_of_reflects_iso _ T
  exact isIso_of_reflects_iso f DerivedCategory.Plus.ι

/-- Over an odd finite field with nontrivial character, a map between
levelwise bounded constructible systems induces an isomorphism of integral
Fourier diagrams exactly when every input level map is invertible. -/
theorem originalOrderFourierTowerMap_isIso_iff (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (M N : ∀ a : ℕ, D a) (u : ∀ a, M (a+1) ⟶ (res (red a)).obj (M a))
    (v : ∀ a, N (a+1) ⟶ (res (red a)).obj (N a)) (f : ∀ a, M a ⟶ N a)
    (sq : ∀ a, u a ≫ (res (red a)).map (f a) = f (a+1) ≫ v a)
    (bM : ∀ a, vectorBoundedConstructible k m (A a) (M a))
    (bN : ∀ a, vectorBoundedConstructible k m (A a) (N a)) :
    IsIso (originalOrderFourierTowerMap B ι ψ m o j M N u v f sq) ↔ ∀ a, IsIso (f a) := by
  have : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  let c := Katz.finiteCharacterResidue ι ψ
  have : LocallyOfFiniteType (affineLineStructureMap k) := locallyOfFiniteType_specPolynomial k
  let jl : CompactificationOf (Over.mk (affineLineStructureMap k)) := IsCofiltered.nonempty.some
  constructor
  · intro iso a
    have e := NatIso.isIso_app_of_isIso (originalOrderFourierTowerMap B ι ψ m o j M N u v f sq) (Opposite.op a)
    have hf : IsIso ((F a).map (f a)) := restrictedIso (Q a) (Ideal.Quotient.mk_surjective) (V) _ e
    let P := vectorBoundedConstructible k m (A a)
    let G := boundedConstructibleVectorTransform k m (A a) (originalOrderCharacter ι ψ a) B o j
    have : G.ReflectsIsomorphisms := boundedConstructibleVectorTransform_reflectsIsomorphisms k m (A a)
      (originalOrderCharacter ι ψ a) B o j jl (originalOrderCharacter_sum c odd nt a) (originalOrder_cardUnit c odd a)
    let g : (⟨M a,bM a⟩ : P.FullSubcategory) ⟶ ⟨N a,bN a⟩ := ObjectProperty.homMk (f a)
    have : IsIso (P.ι.map (G.map g)) := hf
    have : IsIso (G.map g) := isIso_of_reflects_iso _ P.ι
    have : IsIso g := isIso_of_reflects_iso _ G
    exact P.ι.map_isIso g
  · intro h
    apply (NatTrans.isIso_iff_isIso_app _).2
    intro a
    have := h a.unop
    exact inferInstanceAs (IsIso ((res (Q a.unop)).map ((F a.unop).map (f a.unop))))

end DimensionGrowth.Fourier
