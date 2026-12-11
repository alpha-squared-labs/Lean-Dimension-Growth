/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleVanishingHypercohomology
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFinitePunctureLocalization
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientEpimorphisms
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import TauCeti.CategoryTheory.Sites.ConstantSheaf

/-! The zero-dimensional support step in SGA 7 I, Exposé I, Corollary 4.3.
Finite geometric support gives positive-degree étale cohomology vanishing
for module sheaves over any commutative coefficient ring. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.EtaleNearbyCycles
set_option quotPrecheck false
variable {R : Type} [CommRing R] {Z : Scheme.{0}}
local notation "Ab" => AddCommGrpCat.{0}
local notation "Mod" => ModuleCat.{0} R
local notation "J" => Z.smallEtaleTopology
local notation "Λ" => (constantSheaf J Mod).obj (ModuleCat.of R R)
local notation "L" => (forget₂ (ModuleCat.{0} ℤ) Ab).inv ⋙ ModuleCat.extendScalars (algebraMap ℤ R)
attribute [local instance] HasExt.standard

/-- For coefficients flat over the integers (in particular ℤℓ), Ext from the
constant free module computes the cohomology of the underlying abelian sheaf. -/
def flatCoefficientCohomology [Module.Flat ℤ R] (G : Sheaf J Mod) (p : ℕ) :
    Abelian.Ext.{1} Λ G p ≃+ Sheaf.H.{0} (underlyingAbelian G) p := by
  let E := (forget₂ (ModuleCat.{0} ℤ) Ab).asEquivalence
  let ext := ModuleCat.extendScalars (algebraMap ℤ R)
  let fl : (algebraMap ℤ R).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have : PreservesFiniteLimits ext := ModuleCat.preservesFiniteLimits_extendScalars_of_flat fl
  let D := forget₂ Mod Ab
  let adj : (L) ⊣ D := (E.symm.toAdjunction.comp (ModuleCat.extendRestrictScalarsAdj (algebraMap ℤ R))).ofNatIsoRight
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl))
  let T := AddCommGrpCat.of (ULift.{0} ℤ)
  let B := ModuleCat.of ℤ ℤ
  let z : E.functor.obj B ≅ T := AddEquiv.ulift.symm.toAddCommGrpIso
  let b : (L).obj T ≅ ModuleCat.of R R :=
    ext.mapIso (E.inverse.mapIso z.symm ≪≫ (E.unitIso.app B).symm) ≪≫
      (EtaleLinearHom.extendScalarsTensor ℤ R B).toModuleIso ≪≫
      (TensorProduct.AlgebraTensorModule.rid ℤ R R).toModuleIso
  let adjS := Sheaf.adjunction (J) adj
  let l := Sheaf.composeAndSheafify (J) (L)
  let u := sheafCompose (J) D
  have : (L).IsLeftAdjoint := adj.isLeftAdjoint
  have : PreservesFiniteLimits l := Sheaf.preservesFiniteLimits_composeAndSheafify _ _
  have : PreservesColimitsOfSize.{0,0} l := adjS.leftAdjoint_preservesColimits
  have : l.Additive := l.additive_of_preserves_binary_products
  have : PreservesLimitsOfSize.{0,0} u := adjS.rightAdjoint_preservesLimits
  have : PreservesFiniteLimits u := inferInstance
  have : u.Additive := u.additive_of_preserves_binary_products
  have : u.PreservesEpimorphisms := ⟨fun {G H} f hf ↦ by
    have : Sheaf.IsLocallySurjective f := (Sheaf.isLocallySurjective_iff_epi' (φ := f)).mpr hf
    exact (Sheaf.isLocallySurjective_iff_epi' (φ := u.map f)).mp ⟨fun y ↦ Presheaf.imageSieve_mem _ f.hom y⟩⟩
  have : PreservesFiniteColimits u := by
    have : u.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels u
    exact Functor.preservesFiniteColimits_of_preservesHomology u
  let e : l.obj ((constantSheaf (J) Ab).obj T) ≅ Λ :=
    (Sheaf.constantSheafCompComposeAndSheafifyIso (J) (L)).app T ≪≫ (constantSheaf (J) Mod).mapIso b
  let a := ((Abelian.extFunctor.{1} p).mapIso e.op).app G
  exact a.addCommGroupIsoToAddEquiv.trans (CategoryTheory.Adjunction.extEquiv.{0,1} adjS (X := (constantSheaf (J) Ab).obj T) (Y := G) (n:=p))

/-- The skyscraper of a module has no positive cohomology. The stalk of
the constant rank-one sheaf is projective for every coefficient ring. -/
theorem moduleSkyscraper_positive (P : GrothendieckTopology.Point.{0} J)
    (M : Mod) (p : ℕ) :
    Subsingleton (Abelian.Ext.{1} Λ (P.skyscraperSheaf M) (p+1)) := by
  let S := P.skyscraperSheafFunctor (A := Mod)
  let F := P.sheafFiber (A := Mod)
  have : S.PreservesEpimorphisms := by
    constructor
    intro B C f hf
    let v := S.map f
    have component (U) : Epi (v.hom.app U) := by
      let ι := P.fiber.obj U.unop
      change Epi (Limits.Pi.map (fun _ : ι ↦ f))
      apply (ModuleCat.epi_iff_surjective _).mpr
      intro x
      let w : ModuleCat.of R R ⟶ ∏ᶜ fun _ : ι ↦ C :=
        ModuleCat.ofHom (LinearMap.toSpanSingleton R ↑(∏ᶜ fun _ : ι ↦ C) x)
      let l := Pi.lift fun i : ι ↦ Projective.factorThru (w ≫ Pi.π _ i) f
      have eq : l ≫ Limits.Pi.map (fun _ : ι ↦ f) = w := by
        apply Pi.hom_ext
        intro i
        simp [l]
      exact ⟨l (1 : R), (ConcreteCategory.congr_hom eq (1 : R)).trans (one_smul R x)⟩
    have : Epi v.hom := NatTrans.epi_of_epi_app _
    exact inferInstanceAs (Epi v)
  have : F.Additive := F.additive_of_preserves_binary_products
  have : S.Additive := S.additive_of_preserves_binary_products
  have : S.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels _
  have : PreservesFiniteColimits S := Functor.preservesFiniteColimits_of_preservesHomology _
  have : Projective (F.obj Λ) :=
    Projective.of_iso (P.sheafFiberConstantSheafIso (ModuleCat.of R R)).symm inferInstance
  have : Subsingleton (Abelian.Ext.{0} (F.obj Λ) M (p+1)) := Abelian.Ext.subsingleton_of_projective _ _ _
  exact (Adjunction.extEquiv.{1,0} P.skyscraperSheafAdjunction
    (X := Λ) (Y := M) (n := p+1)).symm.injective.subsingleton

variable {I Ω : Type} [Finite I] [Field Ω] [IsSepClosed Ω] (points : I → (Spec (.of Ω) ⟶ Z))
  [∀ t, IsClosedImmersion (points t)]
local notation:max "val" t:max => points t (default : Spec (.of Ω))

/-- Any module sheaf supported at finitely many closed geometric points has
no higher cohomology, including non-free or torsion sheaves over ℤℓ. -/
theorem finiteSupport_positive (G : Sheaf J Mod) (p : ℕ)
    (distinct : Function.Injective fun t ↦ val t)
    (supported : ∀ x : Z, (∀ t, x ≠ val t) → IsZero
      ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj G)) :
    Subsingleton (Abelian.Ext.{1} Λ G (p+1)) := by
  let P t := Scheme.pointSmallEtale (points t)
  let B t := (P t).skyscraperSheaf ((P t).sheafFiber.obj G)
  let E := Abelian.extFunctorObj.{1} Λ (p+1)
  let := Fintype.ofFinite I
  have : IsIso (punctureGerms points G) := punctureGerms_isIso points G distinct supported
  have : PreservesLimit (Discrete.functor B) E := preservesProduct_of_preservesBiproduct E
  have zero : IsZero (∏ᶜ fun t ↦ E.obj (B t)) := by
    rw [IsZero.iff_id_eq_zero]
    apply Pi.hom_ext
    intro t
    exact (AddCommGrpCat.isZero_iff_subsingleton.mpr
      (moduleSkyscraper_positive (P t) ((P t).sheafFiber.obj G) p)).eq_of_tgt _ _
  exact AddCommGrpCat.subsingleton_of_isZero (zero.of_iso
    (E.mapIso (asIso (punctureGerms points G)) ≪≫ asIso (piComparison E B)))

omit [Finite I] [IsSepClosed Ω] in
/-- A closed geometric point has zero-dimensional closure in the special fibre. -/
theorem supportDimLE_of_points (G : Sheaf J Mod)
    (supported : ∀ x : Z, (∀ t, x ≠ val t) →
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj G)) :
    supportDimLE G 0 := by
  classical
  intro x nonzero
  obtain ⟨a,rfl⟩ : ∃ a, val a = x := by
    by_contra! h
    exact nonzero (supported x (fun t ↦ (h t).symm))
  let D : Set Z := {val a}
  have eq : Set.range (points a) = D := by
    ext z
    constructor
    · rintro ⟨y,rfl⟩
      exact congrArg (fun v ↦ points a v) (Subsingleton.elim y default)
    · rintro (rfl : z = val a)
      exact ⟨default,rfl⟩
  have closed : IsClosed D := eq ▸ (points a).isClosedEmbedding.isClosed_range
  refine ⟨0,?_,le_rfl⟩
  change topologicalKrullDim (closure D) ≤ 0
  rw [closed.closure_eq]
  exact topologicalKrullDim_zero_of_discreteTopology D

attribute [local instance] HasDerivedCategory.standard
variable {X U : Scheme.{0}} (j : U ⟶ X) (i : Z ⟶ X)
  (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))

/-- In the isolated singularity case only the upper-degree bound of SGA 7 I,
4.2(i) is needed. Higher cohomology on the finite singular support is
proved here for the actual sheaves and the given coefficient ring. -/
theorem globalSpecialization_isolated (n : ℕ)
    (upper : ∀ q : ℕ, n < q → IsZero ((nearby (R := R) j i F).homology (q:ℤ)))
    (distinct : Function.Injective fun t ↦ val t)
    (outside : ∀ q : ℤ, -1 ≤ q → ∀ x : Z, (∀ t, x ≠ val t) →
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj ((vanishing j i F).homology q))) :
    Function.Surjective (globalSpecialization j i F ((n:ℤ)+1)) ∧
      ∀ m : ℤ, (n:ℤ)+1 < m → Function.Bijective (globalSpecialization j i F m) := by
  have singular (q : ℤ) (hq : -1 ≤ q) := supportDimLE_of_points points _ (outside q hq)
  have localBound (q : ℤ) (hq : -1 ≤ q) : supportDimLE ((vanishing j i F).homology q) ((n:ℤ)-q) := by
    by_cases high : (n:ℤ) < q
    · obtain ⟨t,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q by omega)
      apply positive_support_of_nearby j i F t (by omega)
      intro x nonzero
      exact (nonzero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.map_isZero (upper t (by omega)))).elim
    · intro x nonzero
      obtain ⟨k,dim,hk⟩ := singular q hq x nonzero
      exact ⟨k,dim,by omega⟩
  have dim (q : ℤ) (r p : ℕ) (_ : supportDimLE ((vanishing j i F).homology q) r) (hp : 2*r < p) :
      Subsingleton (Abelian.Ext.{1} Λ ((vanishing j i F).homology q) p) := by
    by_cases hq : -1 ≤ q
    · obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
      exact finiteSupport_positive points _ v distinct (outside q hq)
    · have := vanishing_strictlyGE j i F
      have hz := (vanishing j i F).isZero_of_isGE (-1) q (by omega)
      exact AddCommGrpCat.subsingleton_of_isZero ((Abelian.extFunctorObj.{1} Λ p).map_isZero hz)
  have result := globalSpecialization_range_of_support j i F n 0 (by decide) localBound singular dim
  refine ⟨?_,fun m hm ↦ result.2 m (by omega)⟩
  exact (congrArg (fun t : ℤ ↦ Function.Surjective (globalSpecialization j i F t))
    (show (n:ℤ)+0+1 = n+1 by omega)).mp result.1

end DimensionGrowth.EtaleNearbyCycles
