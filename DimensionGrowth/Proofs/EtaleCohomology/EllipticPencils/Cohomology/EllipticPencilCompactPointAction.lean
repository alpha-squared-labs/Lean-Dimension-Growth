/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilArithmeticPointAction
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilCompactBoundaryPullback

/-! On an interior rational point, the descent action on the projective
extension by zero gives the same Frobenius as the twisted dual on the open. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial
open scoped Classical
namespace DimensionGrowth.EtaleCompactSections

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ U) {R : Type} [Ring R]
local notation "Ψ" => Scheme.pointSmallEtale p
local notation "Φ" => Scheme.pointSmallEtale (p ≫ j)
local notation "A" => ModuleCat.{0} R
local notation "L" => extensionByZero j R
local notation "adj" => extensionByZeroAdjunction (R := R) j
local notation "e" => extensionByZero_interiorStalk (R := R) j p

/-- The comparison with an interior stalk sends a germ to the germ of
its image under the unit of extension by zero and restriction. -/
theorem extensionByZero_interiorStalk_unit_germ (G : Sheaf U.smallEtaleTopology A)
    (V : U.Etale) (y : (Ψ).fiber.obj V) :
    (Ψ).toPresheafFiber V y G.obj ≫ (e).inv.app G =
      ((adj).unit.app G).hom.app (op V) ≫ (Φ).toPresheafFiber ((openSite j).obj V)
        ((openPointFibreEquiv j p V).symm y) ((L).obj G).obj := by
  let b : openSite j ⋙ (Φ).fiber ≅ (Ψ).fiber :=
    NatIso.ofComponents (fun W ↦ (openPointFibreEquiv j p W).toIso) fun _ ↦ rfl
  have mate : conjugateEquiv ((adj).comp (Φ).skyscraperSheafAdjunction) (Ψ).skyscraperSheafAdjunction
      (e).inv = ((Φ).skyscraperSheafFunctorCompSheafPushforwardContinuousIso (openSite j) b A).hom := by
    simp [extensionByZero_interiorStalk,b]
  have h := unit_conjugateEquiv ((adj).comp (Φ).skyscraperSheafAdjunction) (Ψ).skyscraperSheafAdjunction (e).inv G
  rw [mate] at h
  let α : (Ψ).presheafFiber.obj G.obj ⟶ (L ⋙ (Φ).sheafFiber).obj G := (e).inv.app G
  let idΦ : (Φ).presheafFiber.obj ((L).obj G).obj ⟶ (L ⋙ (Φ).sheafFiber).obj G := 𝟙 _
  have rhs : ((Ψ).skyscraperSheafAdjunction.unit.app G ≫ (Ψ).skyscraperSheafFunctor.map α).hom =
      (Ψ).skyscraperPresheafHomEquiv α := by
    rw [← (Ψ).skyscraperSheafAdjunction.homEquiv_unit G _ α]
    exact (Ψ).skyscraperSheafAdjunction_homEquiv_apply_hom α
  have lhs : ((Φ).skyscraperSheafAdjunction.unit.app ((L).obj G)).hom = (Φ).skyscraperPresheafHomEquiv idΦ := by
    rw [← (Φ).skyscraperSheafAdjunction.homEquiv_id ((L).obj G)]
    exact (Φ).skyscraperSheafAdjunction_homEquiv_apply_hom idΦ
  have w := congrArg (fun g : G ⟶ _ ↦ g.hom.app (op V) ≫ Pi.π _ y) h.symm
  erw [rhs, (Ψ).skyscraperPresheafHomEquiv_app_π] at w
  refine w.trans ?_
  simp only [Adjunction.comp_unit_app]
  erw [Category.assoc, (Φ).skyscraperSheafFunctorCompSheafPushforwardContinuousIso_hom_app_hom_app_π,
    Category.assoc]
  congr 1
  erw [congrArg (·.app (op ((openSite j).obj V))) lhs, (Φ).skyscraperPresheafHomEquiv_app_π, Category.comp_id]
  rfl

/-- Naturality of the interior comparison under a change of the point
acting on the same lifted neighbourhoods before and after the immersion. -/
theorem extensionByZero_interiorStalk_pointMap (u : (Ψ) ⟶ (Ψ)) (v : (Φ) ⟶ (Φ))
    (moves : ∀ (V : U.Etale) (y : (Ψ).fiber.obj V),
      v.hom.app ((openSite j).obj V) ((openPointFibreEquiv j p V).symm y) =
        (openPointFibreEquiv j p V).symm (u.hom.app V y)) (G : Sheaf U.smallEtaleTopology A) :
    (e).inv.app G ≫ v.sheafFiber.app ((L).obj G) = u.sheafFiber.app G ≫ (e).inv.app G := by
  apply (Ψ).presheafFiber_hom_ext
  intro V y
  change (Ψ).toPresheafFiber V y G.obj ≫ (e).inv.app G ≫ v.presheafFiber.app _ =
    (Ψ).toPresheafFiber V y G.obj ≫ u.presheafFiber.app G.obj ≫ (e).inv.app G
  rw [← Category.assoc, extensionByZero_interiorStalk_unit_germ,Category.assoc]
  erw [AffineEtaleStalk.pointMap_germ v ((L).obj G).obj ((openSite j).obj V) ((openPointFibreEquiv j p V).symm y)]
  rw [moves, ← Category.assoc _ (u.presheafFiber.app G.obj), AffineEtaleStalk.pointMap_germ u G.obj V y,
    extensionByZero_interiorStalk_unit_germ]

def precomposeSitePoint {Y : Scheme.{0}} (s : Spec (.of Ω) ⟶ Y)
    (h : Spec (.of Ω) ⟶ Spec (.of Ω)) (fixed : h ≫ s = s) :
    Scheme.pointSmallEtale s ⟶ Scheme.pointSmallEtale s :=
  ⟨Functor.whiskerLeft (Scheme.Etale.forget _) (coyoneda.map (Over.homMk h fixed : Over.mk s ⟶ Over.mk s).op)⟩

/-- Changing the lift in the site point commutes with the usual
comparison between the abelian-group stalk and the underlying module stalk. -/
theorem underlyingStalk_pointMap {Y : Scheme.{0}} {T : Type} [CommRing T]
    (P : GrothendieckTopology.Point.{0} Y.smallEtaleTopology) (v : P ⟶ P)
    (F : Sheaf Y.smallEtaleTopology (ModuleCat.{0} T)) :
    let E := forget₂ (ModuleCat.{0} T) AddCommGrpCat.{0}
    v.sheafFiber.app (underlyingAbelian F) ≫ (P.sheafFiberCompIso E).hom.app F =
      (P.sheafFiberCompIso E).hom.app F ≫ E.map (v.sheafFiber.app F) := by
  intro E
  have germ : v.presheafFiber.app (F.obj ⋙ E) ≫ (P.presheafFiberCompIso E).hom.app F.obj =
      (P.presheafFiberCompIso E).hom.app F.obj ≫ E.map (v.presheafFiber.app F.obj) := by
    apply P.presheafFiber_hom_ext
    intro V y
    rw [← Category.assoc, AffineEtaleStalk.pointMap_germ, P.toPresheafFiber_presheafFiberCompIso_hom_app,
      ← Category.assoc, P.toPresheafFiber_presheafFiberCompIso_hom_app,← E.map_comp,AffineEtaleStalk.pointMap_germ]
  exact germ

end DimensionGrowth.EtaleCompactSections

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
open EllipticArtinSchreier ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] (m d e t : k) (smooth : (fixedSquareDoubleCover m d e t).curve.IsElliptic)
  (f : FixedSquareEllipticOpen.Ring m d e →+* k)
  (over : f.comp (algebraMap k[X] (FixedSquareEllipticOpen.Ring m d e)) = eval₂RingHom (algebraMap k k) t)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local notation "j" => (parameterCompactification k (fixedSquareDiscriminant m d e)).j
local notation "jg" => (parameterCompactification κ (fixedSquareDiscriminant (inc m) (inc d) (inc e))).j
local notation "s₀" => rationalGeometricLift m d e t smooth
local notation "p₀" => Spec.map (CommRingCat.ofHom ((inc).comp f))
local notation "π₀" => pencilLineProjection k
local notation "h" σ:arg => Spec.map (CommRingCat.ofHom (σ).toRingHom)

include over in
theorem rationalCompactLift_projection : (s₀ ≫ jg) ≫ π₀ = p₀ ≫ j := by
  rw [Category.assoc,← pencilProjection_chart,← Category.assoc,rationalGeometricLift_projection m d e t smooth f over]

theorem rationalCompactLift_constant (σ : κ ≃ₐ[k] κ) :
    (s₀ ≫ jg) ≫ (pencilLineConstantIso σ).hom = (h σ) ≫ (s₀ ≫ jg) := by
  rw [Category.assoc,← pencilConstantIso_chart,← Category.assoc,rationalGeometricLift_constant,Category.assoc]

private theorem compactSource_fixed (σ : κ ≃ₐ[k] κ) : (h σ) ≫ (p₀ ≫ j) = p₀ ≫ j := by
  have eq : (h σ) ≫ p₀ = p₀ := by
    rw [← Spec.map_comp]
    apply congrArg (fun g : FixedSquareEllipticOpen.Ring m d e →+* κ ↦ Spec.map (CommRingCat.ofHom g))
    ext a
    exact σ.commutes (f a)
  rw [← Category.assoc,eq]

variable [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
local notation "T" n:arg => torsionTwistedDual m d e n k
local notation "G" n:arg => (extensionByZero (j) (Level k n)).obj (T n)
local notation "Fr" => geometricConstantFrobenius k
local notation "J" n:arg => (arithmeticPointStalkIso (A := ModuleCat (Level k n)) (s₀ ≫ jg) π₀ (p₀ ≫ j)
  (rationalCompactLift_projection m d e t smooth f over)).app (G n)
local notation "U" n:arg => (extensionByZero_interiorStalk j p₀).app (T n)

/-- Descent on the module sheaf obtained by arithmetic extension by zero
and pullback to the geometric projective line. -/
abbrev rationalCompactDeckAction (σ : κ ≃ₐ[k] κ) (n : ℕ) :=
  descendedDeckStalk (pencilLineConstantIso σ) (s₀ ≫ jg) (h σ) (rationalCompactLift_constant m d e t smooth σ)
    π₀ (pencilLineConstantIso_projection σ) (G n)

/-- Comparison of the actual projective coefficient stalk with the
original arithmetic twisted dual stalk, including extension by zero. -/
abbrev rationalCompactStalkIso (n : ℕ) := J n ≪≫ U n

theorem rationalCompactDeckAction_arithmetic (σ : κ ≃ₐ[k] κ) (n : ℕ) :
    (rationalCompactStalkIso m d e t smooth f over n).inv ≫ rationalCompactDeckAction m d e t smooth σ n =
      (AffineEtaleStalk.pointMap f σ).sheafFiber.app (T n) ≫ (rationalCompactStalkIso m d e t smooth f over n).inv := by
  let u := AffineEtaleStalk.pointMap f σ
  let v := precomposeSitePoint (p₀ ≫ j) (h σ) (compactSource_fixed m d e f σ)
  have extAction : (U n).inv ≫ v.sheafFiber.app (G n) = u.sheafFiber.app (T n) ≫ (U n).inv :=
    extensionByZero_interiorStalk_pointMap (j) (p₀) u v (fun _ _ ↦ Over.OverMorphism.ext rfl) (T n)
  have desc : (J n).inv ≫ rationalCompactDeckAction m d e t smooth σ n = v.sheafFiber.app (G n) ≫ (J n).inv :=
    descendedDeckStalk_arithmetic (pencilLineConstantIso σ) (s₀ ≫ jg) (h σ) (rationalCompactLift_constant m d e t smooth σ)
      π₀ (pencilLineConstantIso_projection σ) (p₀ ≫ j) (rationalCompactLift_projection m d e t smooth f over) v
      (fun _ _ ↦ rfl) (G n)
  change ((U n).inv ≫ (J n).inv) ≫ _ = _ ≫ (U n).inv ≫ (J n).inv
  rw [Category.assoc,desc,← Category.assoc,extAction,Category.assoc]

local notation "Ab" => AddCommGrpCat.{0}
local notation "fg" n:arg => forget₂ (ModuleCat.{0} (Level k n)) Ab
local notation "Jab" n:arg => (arithmeticPointStalkIso (A := Ab) (s₀ ≫ jg) π₀ (p₀ ≫ j)
  (rationalCompactLift_projection m d e t smooth f over)).app (underlyingAbelian (G n))
local notation "Eab" n:arg => ((Scheme.pointSmallEtale (p₀ ≫ j)).sheafFiberCompIso (fg n)).app (G n)
local notation "α" σ:arg => pencilLineConstantIso σ

abbrev rationalCompactAbelianAction (σ : κ ≃ₐ[k] κ) (n : ℕ) :=
  descendedDeckStalk (α σ) (s₀ ≫ jg) (h σ) (rationalCompactLift_constant m d e t smooth σ)
    π₀ (pencilLineConstantIso_projection σ) (underlyingAbelian (G n))

abbrev rationalCompactAbelianStalkIso (n : ℕ) := (Jab n) ≪≫ (Eab n) ≪≫ (fg n).mapIso (U n)

/-- On the abelian coefficient sheaf used for compact cohomology, the
projective local descent action is still the original Galois point map. -/
theorem rationalCompactAbelianAction_arithmetic (σ : κ ≃ₐ[k] κ) (n : ℕ) :
    (rationalCompactAbelianStalkIso m d e t smooth f over n).inv ≫ rationalCompactAbelianAction m d e t smooth σ n =
      (fg n).map ((AffineEtaleStalk.pointMap f σ).sheafFiber.app (T n)) ≫
        (rationalCompactAbelianStalkIso m d e t smooth f over n).inv := by
  let u := AffineEtaleStalk.pointMap f σ
  let v := precomposeSitePoint (p₀ ≫ j) (h σ) (compactSource_fixed m d e f σ)
  have extAction := extensionByZero_interiorStalk_pointMap (j) (p₀) u v
    (fun _ _ ↦ Over.OverMorphism.ext rfl) (T n)
  have dm : (fg n).map (U n).inv ≫ (fg n).map (v.sheafFiber.app (G n)) =
      (fg n).map (u.sheafFiber.app (T n)) ≫ (fg n).map (U n).inv :=
    ((fg n).map_comp ..).symm.trans (((fg n).congr_map extAction).trans ((fg n).map_comp ..))
  have nat : v.sheafFiber.app (underlyingAbelian (G n)) ≫ (Eab n).hom =
      (Eab n).hom ≫ (fg n).map (v.sheafFiber.app (G n)) :=
    underlyingStalk_pointMap (Scheme.pointSmallEtale (p₀ ≫ j)) v (G n)
  have lift : (Eab n).inv ≫ v.sheafFiber.app (underlyingAbelian (G n)) =
      (fg n).map (v.sheafFiber.app (G n)) ≫ (Eab n).inv := by
    apply (cancel_mono (Eab n).hom).mp
    rw [Category.assoc,nat,← Category.assoc,(Eab n).inv_hom_id,Category.id_comp,Category.assoc,
      (Eab n).inv_hom_id]
    exact (Category.comp_id ((fg n).map (v.sheafFiber.app (G n)))).symm
  have desc : (Jab n).inv ≫ rationalCompactAbelianAction m d e t smooth σ n =
      v.sheafFiber.app (underlyingAbelian (G n)) ≫ (Jab n).inv :=
    descendedDeckStalk_arithmetic (α σ) (s₀ ≫ jg) (h σ) (rationalCompactLift_constant m d e t smooth σ)
      π₀ (pencilLineConstantIso_projection σ) (p₀ ≫ j) (rationalCompactLift_projection m d e t smooth f over) v
      (fun _ _ ↦ rfl) (underlyingAbelian (G n))
  simp only [rationalCompactAbelianStalkIso,Iso.trans_inv,Functor.mapIso_inv,Category.assoc]
  rw [desc,← Category.assoc (Eab n).inv,lift,Category.assoc,← Category.assoc ((fg n).map (U n).inv),dm,Category.assoc]

include f over in
/-- The actual projective abelian fibre arrows between adjacent
coefficient levels commute with the deck action. -/
theorem rationalCompactAbelianAction_transition (n : ℕ) :
    let Q := arithmeticPullback π₀ Ab ⋙ (Scheme.pointSmallEtale (s₀ ≫ jg)).sheafFiber
    let step := compactAbelianMap (j) (reduce k n.le_succ) (torsionTwistedDualReduction k m d e n)
    Q.map step ≫ rationalCompactAbelianAction m d e t smooth Fr n =
      rationalCompactAbelianAction m d e t smooth Fr (n+1) ≫ Q.map step :=
  descendedDeckStalk_natural (α Fr) (s₀ ≫ jg) (h Fr) (rationalCompactLift_constant m d e t smooth Fr)
    π₀ (pencilLineConstantIso_projection Fr) (p₀ ≫ j) (rationalCompactLift_projection m d e t smooth f over)
    (precomposeSitePoint (p₀ ≫ j) (h Fr) (compactSource_fixed m d e f Fr)) (fun _ _ ↦ rfl)
    (compactAbelianMap (j) (reduce k n.le_succ) (torsionTwistedDualReduction k m d e n))

variable {z : Alg k} (root : z ^ Fintype.card k - z = algebraMap k (Alg k) t)
local notation "b" => evaluationCompatibleBases (Ω := κ) m d e t f over
local notation "M" => coherentDualGerms m d e t f over root b
local notation "ev" n:arg => (rationalCompactStalkIso m d e t smooth f over n).inv

set_option maxHeartbeats 650000 in
/-- The same integral geometric Frobenius is characterized by its
coordinates on the projective compact coefficient stalks. -/
theorem rationalCompactFrobenius_iff (F : Module.End (Integral k) M) :
    F = rationalGeometricFrobenius m d e t smooth f over root ↔
      ∀ v n, (ev n) ((F v).val n) = rationalCompactDeckAction m d e t smooth Fr n ((ev n) (v.val n)) := by
  have point (v : M) (n : ℕ) : (ev n) ((coherentDualGermAction m d e t f over root b Fr v).val n) =
      rationalCompactDeckAction m d e t smooth Fr n ((ev n) (v.val n)) := by
    rw [coherentDualGermAction_level]
    exact (ConcreteCategory.congr_hom (rationalCompactDeckAction_arithmetic m d e t smooth f over Fr n) (v.val n)).symm
  rw [rationalGeometricFrobenius_eq]
  refine ⟨fun eq ↦ eq ▸ point,fun cond ↦ LinearMap.ext fun v ↦ Subtype.ext (funext fun n ↦ ?_)⟩
  exact (rationalCompactStalkIso m d e t smooth f over n).symm.toLinearEquiv.injective
    ((cond v n).trans (point v n).symm)

/-- Specialization of the integral action specified by the stalks of
the compact coefficient has the required local trace and weight. -/
theorem rationalCompactFrobenius_traceAndWeight (F : Module.End (Integral k) M)
    (coordinates : ∀ v n, (ev n) ((F v).val n) = rationalCompactDeckAction m d e t smooth Fr n ((ev n) (v.val n)))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) :
    letI := (specialize k ι ψ).toAlgebra
    ι (LinearMap.trace Coeff _ (F.baseChange Coeff)) =
        ψ t * ((fixedSquareDoubleCover m d e t).curve.frobeniusTrace : ℂ) ∧
      ∀ μ, Module.End.HasEigenvalue (F.baseChange Coeff) μ → TauCeti.IsIotaPure ι (Fintype.card k) 1 μ := by
  rw [(rationalCompactFrobenius_iff m d e t smooth f over root F).mpr coordinates]
  exact rationalGeometricFrobenius_traceAndWeight m d e t smooth f over root ι ψ odd

end DimensionGrowth.FixedSquareEllipticOpen
