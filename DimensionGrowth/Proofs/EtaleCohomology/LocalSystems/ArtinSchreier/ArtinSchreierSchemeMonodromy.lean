/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierEtaleFrobenius
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneFiniteMonodromyCompanions
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSheaf.Cover

/-! Comparison of the Artin–Schreier phase on the small étale site with the
finite étale cover and fundamental group used in Stacks 03VH. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Matrix
namespace DimensionGrowth.ArtinSchreierTwist
namespace SchemeMonodromy
set_option quotPrecheck false

variable {k A Ω : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A]
  [Field Ω] [IsAlgClosed Ω] (f : A →+* Ω) (r : A)

abbrev basePoint : GeometricPoint (Spec (.of A)) where
  residueField := Ω
  hom := Spec.map (CommRingCat.ofHom f)

local notation "Y" => Stacks.ArtinSchreier.cover k A r
local notation "T" => Stacks.ArtinSchreier.torsorCover k A r
local notation "F" => finiteEtaleFiberFunctor (basePoint f)

/-- The project and Stacks use the same generator and the same deck translation. -/
theorem deck_eq (a : k) :
    (deck k r a).val = (Stacks.ArtinSchreier.translate k r a).toRingHom := by
  apply AdjoinRoot.ringHom_ext
  · exact (deck k r a).property.trans (RingHom.ext (fun x => ((Stacks.ArtinSchreier.translate k r a).commutes x).symm))
  · exact (deck_generator k r a).trans (Stacks.ArtinSchreier.translate_root k r a).symm

/-- Lifts in the finite étale fibre functor agree with geometric lifts on the small site. -/
def siteLiftsEquiv (et : Algebra.Etale A (Cover k r)) :
    (F).obj (Y) ≃ geometricLifts r et f where
  toFun p := Over.homMk p.val p.property
  invFun p := ⟨p.left, Over.w p⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem siteLiftsEquiv_deck (et : Algebra.Etale A (Cover k r)) (a : k) (p : (F).obj (Y)) :
    siteLiftsEquiv f r et ((F).map (Stacks.ArtinSchreier.coverTranslate k A r a) p) =
      (sitePointOf f).fiber.map (siteDeck k r et a) (siteLiftsEquiv f r et p) := by
  apply Over.OverMorphism.ext
  change p.val ≫ Spec.map (CommRingCat.ofHom _) = p.val ≫ Spec.map (CommRingCat.ofHom _)
  rw [deck_eq]

variable [ConnectedSpace (Spec (.of A))]
variable {K : Type} {P : Type*} [Field K]
variable (ψ : AddChar k K) (x : GeometricPoint (Spec (CommRingCat.of A)))

/-- Each geometric fibre of the phase cover contains a root, including over a
geometric point given as an arbitrary scheme morphism. -/
def fibreLift (s : GeometricPoint (Spec (.of A))) :
    (finiteEtaleFiberFunctor s).obj (Stacks.ArtinSchreier.cover k A r) := by
  let h := (Spec.preimage s.hom).hom
  let : Algebra k s.residueField := (h.comp (algebraMap k A)).toAlgebra
  let u := (exists_root k s.residueField (h r)).choose
  let t := (pointsEquiv k r h).symm ⟨u, (exists_root k s.residueField (h r)).choose_spec⟩
  refine ⟨Spec.map (CommRingCat.ofHom t.val), ?_⟩
  change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap A (Cover k r))) = s.hom
  exact (Spec.map_comp (CommRingCat.ofHom (algebraMap A (Cover k r))) (CommRingCat.ofHom t.val)).symm.trans
    ((congrArg (fun j : A →+* s.residueField ↦ Spec.map (CommRingCat.ofHom j)) t.property).trans
      (Spec.map_preimage s.hom))

/-- The inverse translation on functions gives the phase character of the scheme
fundamental group, with the geometric Frobenius convention. -/
def character (lift : (finiteEtaleFiberFunctor x).obj (Stacks.ArtinSchreier.cover k A r)) : EtaleFundamentalGroup (Spec (CommRingCat.of A)) x →* Kˣ :=
  ψ.toMonoidHom.toHomUnits.comp ((Stacks.ArtinSchreier.torsorCover k A r).character x lift)⁻¹

theorem character_continuous (lift : (finiteEtaleFiberFunctor x).obj (Stacks.ArtinSchreier.cover k A r)) [TopologicalSpace Kˣ] :
    Continuous (character r ψ x lift) := by
  let : TopologicalSpace (Multiplicative k) := ⊥
  let : DiscreteTopology (Multiplicative k) := ⟨rfl⟩
  exact (continuous_of_discreteTopology
    (f := fun a : Multiplicative k => ψ.toMonoidHom.toHomUnits a⁻¹)).comp
    ((T).continuous_character x lift)

/-- The rank-one scheme representation satisfies all three arithmetic clauses
of Stacks 03VH for every Frobenius family and coefficient embedding. -/
theorem character_deligneConclusions [CharZero K] (lift : (finiteEtaleFiberFunctor x).obj (Stacks.ArtinSchreier.cover k A r)) (Fr : P → EtaleFundamentalGroup (Spec (CommRingCat.of A)) x) (p : ℕ) (ι : K →+* ℂ) :
    Stacks.EtaleCohomology.HasDeligneConclusions Fr p ι
      ((GeneralLinearGroup.scalar (Fin 1)).comp (character r ψ x lift)) := by
  let : TopologicalSpace (Multiplicative k) := ⊥
  let : DiscreteTopology (Multiplicative k) := ⟨rfl⟩
  let χ := ψ.toMonoidHom.comp (invMonoidHom : Multiplicative k →* Multiplicative k)
  exact Deligne.finiteCharacter_deligneConclusions ((T).character x lift)
    ((T).continuous_character x lift) χ Fr p ι


theorem character_transport {x₁ x₂ : GeometricPoint (Spec (.of A))}
    (path : finiteEtaleFiberFunctor x₁ ≅ finiteEtaleFiberFunctor x₂)
    (v₁ : (finiteEtaleFiberFunctor x₁).obj (Stacks.ArtinSchreier.cover k A r))
    (v₂ : (finiteEtaleFiberFunctor x₂).obj (Stacks.ArtinSchreier.cover k A r))
    (σ : EtaleFundamentalGroup _ x₁) :
    character r ψ x₂ v₂ (etaleFundamentalGroupMulEquiv path σ) = character r ψ x₁ v₁ σ :=
  congrArg (fun a : Multiplicative k ↦ ψ.toMonoidHom.toHomUnits a⁻¹)
    ((Stacks.ArtinSchreier.torsorCover k A r).character_etaleFundamentalGroupMulEquiv path v₁ v₂ σ)

/-- The actual representation with its continuous topology and all arithmetic
inputs of 03VH. The lift used to write it can be chosen at every base point. -/
abbrev phaseRepresentation : EtaleFundamentalGroup (Spec (.of A)) x →* GL (Fin 1) K :=
  (GeneralLinearGroup.scalar (Fin 1)).comp (character r ψ x (fibreLift (k := k) r x))

theorem phaseRepresentation_input [CharZero K] [TopologicalSpace (GL (Fin 1) K)]
    (Fr : P → EtaleFundamentalGroup (Spec (.of A)) x) (p : ℕ) :
    Continuous (phaseRepresentation r ψ x) ∧ ∀ ι : K →+* ℂ,
      Stacks.EtaleCohomology.HasDeligneConclusions Fr p ι (phaseRepresentation r ψ x) := by
  let : TopologicalSpace (Multiplicative k) := ⊥
  let : DiscreteTopology (Multiplicative k) := ⟨rfl⟩
  let v := fibreLift (k := k) r x
  exact ⟨(continuous_of_discreteTopology
    (f := fun a : Multiplicative k ↦ GeneralLinearGroup.scalar (Fin 1) (ψ.toMonoidHom.toHomUnits a⁻¹))).comp
      ((T).continuous_character x v), character_deligneConclusions r ψ x v Fr p⟩

section ResidueField
variable {L : Type} [Field L] [Algebra L Ω] (φ : A →+* L)
local notation "point" => basePoint ((algebraMap L Ω).comp φ)

/-- Restriction of a residue-field automorphism to the finite étale fibre functor. -/
def localFibreMap (g : Ω ≃ₐ[L] Ω) :
    finiteEtaleFiberFunctor (point) ⟶ finiteEtaleFiberFunctor (point) where
  app Z := ↾ fun v ↦ ⟨Spec.map (CommRingCat.ofHom g.toRingEquiv.toRingHom) ≫ v.val, by
    rw [Category.assoc, v.property]
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    apply congrArg (fun j : A →+* Ω ↦ Spec.map (CommRingCat.ofHom j))
    exact RingHom.ext fun a ↦ g.commutes (φ a)⟩
  naturality _ _ _ := by
    ext v
    exact Subtype.ext (Category.assoc _ _ _).symm

omit [ConnectedSpace (Spec (.of A))] in
theorem localFibreMap_one : localFibreMap φ (1 : Ω ≃ₐ[L] Ω) = 𝟙 _ := by
  ext Z v
  apply Subtype.ext
  change Spec.map (𝟙 _) ≫ v.val = v.val
  rw [Spec.map_id, Category.id_comp]

omit [ConnectedSpace (Spec (.of A))] in
theorem localFibreMap_mul (g h : Ω ≃ₐ[L] Ω) :
    localFibreMap φ (g * h) = localFibreMap φ h ≫ localFibreMap φ g := by
  ext Z v
  apply Subtype.ext
  change Spec.map _ ≫ v.val = Spec.map _ ≫ Spec.map _ ≫ v.val
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

def localGalois : (Ω ≃ₐ[L] Ω) →* EtaleFundamentalGroup (Spec (.of A)) (point) where
  toFun g := Aut.of {
    hom := localFibreMap φ g
    inv := localFibreMap φ g⁻¹
    hom_inv_id := by rw [← localFibreMap_mul, inv_mul_cancel, localFibreMap_one]
    inv_hom_id := by rw [← localFibreMap_mul, mul_inv_cancel, localFibreMap_one] }
  map_one' := Aut.ext (Iso.ext (localFibreMap_one φ))
  map_mul' g h := Aut.ext (Iso.ext (localFibreMap_mul φ g h))

variable [Algebra k L] [Algebra k Ω] [IsScalarTower k L Ω]
  (over : ∀ a : k, φ (algebraMap k A a) = algebraMap k L a)
  (et : Algebra.Etale A (Cover k r))

local notation "b" => ((algebraMap L Ω).comp φ)
local notation "roots" => ((siteLiftsEquiv (k := k) (b) r et).trans (rootAtPoint r et (b)))

include over in
/-- The scheme character restricts to the action on roots of the very same project phase. -/
theorem character_localGalois (lift : (finiteEtaleFiberFunctor (point)).obj (Stacks.ArtinSchreier.cover k A r))
    (g : Ω ≃ₐ[L] Ω) :
    character r ψ (point) lift (localGalois φ g) =
      ArtinSchreierTwist.character ψ ((roots) lift).property g := by
  let t := (Stacks.ArtinSchreier.torsorCover k A r).character (point) lift
  have moved := (Stacks.ArtinSchreier.torsorCover k A r).smul_eq_character (point) lift (localGalois φ g) lift
  have e := congrArg (fun y ↦ ((roots) y).val) moved
  have hroot : (roots) ((localGalois φ g) • lift) =
      move (φ r) g ((roots) lift) :=
    pointMap_root r et φ g (siteLiftsEquiv (b) r et lift)
  change ((roots) ((localGalois φ g) • lift)).val =
    ((roots) ((finiteEtaleFiberFunctor (point)).map (Stacks.ArtinSchreier.coverTranslate k A r
      (t (localGalois φ g)).toAdd) lift)).val at e
  rw [hroot] at e
  change g ((roots) lift).val = (rootAtPoint r et (b) (siteLiftsEquiv (b) r et _)).val at e
  rw [siteLiftsEquiv_deck] at e
  have deckAct := geometricPointsEquiv_deck k r et (b) (geometricBase_compatible (Ω := Ω) φ over)
    (t (localGalois φ g)).toAdd (siteLiftsEquiv (b) r et lift)
  change g ((roots) lift).val = (pointsEquiv k r (b) (geometricPointsEquiv k r et (b) _)).val at e
  rw [deckAct] at e
  have eq : t (localGalois φ g) = translation ((roots) lift).property g := by
    apply Multiplicative.toAdd.injective
    apply (algebraMap k Ω).injective
    rw [translation_spec]
    exact eq_sub_of_add_eq' e.symm
  change ψ.toMonoidHom.toHomUnits ((t (localGalois φ g))⁻¹) = _
  rw [eq, map_inv]
  rfl

include over in
/-- Every finite residue field gives the original additive phase on geometric Frobenius. -/
theorem character_geometricFrobenius [Fintype L] [Algebra.IsAlgebraic L Ω]
    (lift : (finiteEtaleFiberFunctor (point)).obj (Stacks.ArtinSchreier.cover k A r)) :
    (character r ψ (point) lift (localGalois φ (FiniteField.frobeniusAlgEquivOfAlgebraic L Ω)⁻¹) : K) =
      ψ (Algebra.trace k L (φ r)) := by
  rw [character_localGalois r ψ φ over (Stacks.ArtinSchreier.etale_ring k r)]
  exact geometricFrobenius_value ψ _

include over in
/-- The rank-one matrix on geometric Frobenius at any finite-field point, after
transport to any geometric base point. Its only entry is the additive phase. -/
theorem phaseRepresentation_frobenius [Fintype L] [Algebra.IsAlgebraic L Ω]
    (path : finiteEtaleFiberFunctor (point) ≅ finiteEtaleFiberFunctor x) (i j : Fin 1) :
    (phaseRepresentation r ψ x (etaleFundamentalGroupMulEquiv path
      (localGalois φ (FiniteField.frobeniusAlgEquivOfAlgebraic L Ω)⁻¹))).val i j =
      ψ (Algebra.trace k L (φ r)) := by
  let g := localGalois φ (FiniteField.frobeniusAlgEquivOfAlgebraic L Ω)⁻¹
  let v := fibreLift (k := k) r (point)
  change (Matrix.scalar (Fin 1) (character r ψ x _ (etaleFundamentalGroupMulEquiv path g) : K)) i j = _
  rw [character_transport r ψ path v _ g, Subsingleton.elim i j, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
  exact character_geometricFrobenius r ψ φ over v

include over in
/-- The restriction of the scheme representation acts by the actual stalk endomorphism
of the project’s small-étale character sheaf for every residue-field automorphism. -/
theorem stalk_localGalois (lift : (finiteEtaleFiberFunctor (point)).obj (Stacks.ArtinSchreier.cover k A r))
    (g : Ω ≃ₐ[L] Ω) (v : ((sitePointOf (b)).sheafFiber (A := ModuleCat K)).obj (characterSheaf r et ψ)) :
    (AffineEtaleStalk.pointMap φ g).sheafFiber.app (characterSheaf r et ψ) v =
      (character r ψ (point) lift (localGalois φ g) : K) • v := by
  rw [character_localGalois r ψ φ over et]
  exact characterSheaf_galois_smul r et ψ φ over ((roots) lift) g v

end ResidueField

end SchemeMonodromy
end DimensionGrowth.ArtinSchreierTwist
