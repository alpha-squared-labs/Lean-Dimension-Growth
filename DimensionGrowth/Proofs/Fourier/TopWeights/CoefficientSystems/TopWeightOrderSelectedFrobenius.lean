/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightOrderCompactFrobenius
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneCanonicalPowerSums

/-! The positive levels of the selected character order compute the
Frobenius of the signed universal coefficient on the entire arithmetic
marked affine scheme. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open DimensionGrowth.Fourier BettiPhaseGraph EtaleCompactSections EtaleLinearHom EllipticArtinSchreier
  KummerSign ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    (r u : A) (T : OpenClosedCut (Spec (.of A))) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (et : Algebra.Etale A (Cover u)) (odd : ringChar k ≠ 2)
    {E Ω : Type} [Field E] [Fintype E] [Field Ω] [Algebra E Ω]
    (f : Spec (.of A) ⟶ Spec (.of E)) (J : CompactificationOf (Over.mk f)) (i : ℤ)
    (p q : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^q)
local notation "Λ" => Integral k
local notation "O" => ↥(characterOrder ι ψ)
local notation "Kχ" => ↥(characterCoefficientField ι ψ)
local notation "π" => (characterOrderMap ι ψ).toRingHom
local notation "h" => (characterOrder ι ψ).val.toRingHom
local notation "Q" => orderToCharacterField ι ψ
local notation "inc" => algebraMap (Kχ) Coeff
local notation "X" => Spec (.of A)
local notation "up" B:arg => sheafCompose (X).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} B)
local notation "D" => signedTower (k:=k) r u et ⋙ T.selector (Λ)
local notation "V" => selectedOrderDiagram r u T ι ψ et
local notation "H" B:arg => compactSupportSheafCohomology B f J Ω i
local notation "φ" B:arg => compactSupportSheafFrobenius B f J Ω p q card i
local notation "w" => Functor.whiskerLeft
local notation "limExt" j:arg => (lim : (ℕᵒᵖ ⥤ _) ⥤ _) ⋙ ModuleCat.extendScalars.{0,0,1} j
local notation "rawFr" => w ((D) ⋙ (up (Λ))) (φ (Λ))
local notation "orderFr" => w (V) (φ (O))
local notation "sp" => stacksCharacterLimit ι ψ

include odd in
/-- Computing with the order before the inverse limit and then in its
finite character field gives a conjugate of the original operator. -/
theorem selectedOrder_frobeniusCoordinates :
    ∃ e : (ModuleCat.extendScalars.{0,0,1} (inc)).obj ((limExt (Q)).obj ((V) ⋙ (H (O)))) ≅
        (sp).obj (((D) ⋙ (up (Λ))) ⋙ (H (Λ))),
      (ModuleCat.extendScalars.{0,0,1} (inc)).map ((limExt (Q)).map (orderFr)) ≫ e.hom =
      e.hom ≫ (sp).map (rawFr) := by
  let C := orderTraceDiagram ι ψ k r ⋙ tensorCoefficientRight
    ((extendCoeff (X) (π)).obj (signSheaf u et (Λ))) ⋙ T.selector (O)
  let source := (C ⋙ (up (O))) ⋙ (H (O))
  let z := w (C ⋙ (up (O))) (φ (O))
  let a := selectedSignedOrderDiagramIso r u T ι ψ et odd
  let a' := Functor.isoWhiskerRight a.symm (up (O))
  let b := Functor.isoWhiskerRight a' (H (O))
  let index := Functor.isoWhiskerRight (Functor.Initial.limIso (E:=ModuleCat.{1} (O)) positivePrecision)
    (ModuleCat.extendScalars.{0,0,1} (h))
  let field : (limExt (Q)) ⋙ ModuleCat.extendScalars.{0,0,1} (inc) ≅ (limExt (h)) :=
    Functor.isoWhiskerLeft (lim (J:=ℕᵒᵖ)) (ModuleCat.extendScalarsComp (Q) (inc)).symm
  obtain ⟨s,sectionEq⟩ := characterOrder_linearSection ι ψ odd
  obtain ⟨compact,comm⟩ := splitOrder_compactFrobenius (Ω:=Ω) (π) (h) s sectionEq f J i p q card (D)
  refine ⟨field.app ((V) ⋙ (H (O))) ≪≫ index.app source ≪≫ (limExt (h)).mapIso b ≪≫ compact,?_⟩
  have nat : z ≫ b.hom = b.hom ≫ w (((D) ⋙ extendCoeff (X) (π)) ⋙ (up (O))) (φ (O)) :=
    NatTrans.ext (funext fun j ↦ ((φ (O)).naturality (a'.hom.app j)).symm)
  have bh := ((limExt (h)).map_comp _ _).symm.trans
    (((limExt (h)).congr_map nat).trans ((limExt (h)).map_comp _ _))
  exact comm_comp_of_comm (field.hom.naturality (orderFr))
    (comm_comp_of_comm (index.hom.naturality z) (comm_comp_of_comm bh comm))

include odd in
/-- The roots with multiplicity come from the Frobenius polynomial over
the original finite two-adic character field. -/
theorem selectedOrder_frobeniusRoots
    [fin : Module.Finite (Kχ) ((limExt (Q)).obj ((V) ⋙ (H (O))))] :
    compactFrobeniusRoots ι ψ (rawFr) =
      ((((limExt (Q)).map (orderFr)).hom.charpoly).map (ι.comp (inc))).roots := by
  let Z := (limExt (Q)).obj ((V) ⋙ (H (O)))
  let z := (limExt (Q)).map (orderFr)
  let F := ModuleCat.extendScalars.{0,0,1} (inc)
  let G := (sp).obj (((D) ⋙ (up (Λ))) ⋙ (H (Λ)))
  let g := (sp).map (rawFr)
  obtain ⟨e,comm⟩ := selectedOrder_frobeniusCoordinates (Ω:=Ω) r u T ι ψ et odd f J i p q card
  have : Module.Finite Coeff (F.obj Z) := inferInstanceAs (Module.Finite Coeff (TensorProduct (Kχ) Coeff Z))
  have : Module.Finite Coeff G := Module.Finite.equiv e.toLinearEquiv
  have conj : e.toLinearEquiv.conj (F.map z).hom = g.hom := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := e.toLinearEquiv.surjective y
    exact (congrArg (fun t ↦ e.toLinearEquiv ((F.map z) t)) (e.toLinearEquiv.symm_apply_apply x)).trans
      (ConcreteCategory.congr_hom comm x)
  have eq : g.hom.charpoly = z.hom.charpoly.map (inc) :=
    (congrArg LinearMap.charpoly conj).symm.trans
      ((e.toLinearEquiv.charpoly_conj (F.map z).hom).trans (z.hom.charpoly_baseChange Coeff))
  rw [compactFrobeniusRoots_eq]
  change (g.hom.charpoly.map ι).roots = _
  rw [eq,Polynomial.map_map]

end DimensionGrowth.Deligne
