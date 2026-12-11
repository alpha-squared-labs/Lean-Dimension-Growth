/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityConstructibleParameterFibre
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleOpenLocalization

/-! Compact higher images commute with the closed quotient of a parameter
open, naturally in torsion coefficient diagrams. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped ZeroObject
namespace DimensionGrowth.EndpointOrthogonality
open Deligne EtaleBaseChange EtaleCompactSections EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
variable {X B : Scheme.{0}} (f : X ⟶ B) (C : TauCeti.Compactification f)
    (R : Type) [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "H" d:arg => chartCompactHigherImage C R d
local notation "pb" u:arg => arithmeticPullback u (M)
local notation "ex" u:arg => extensionByZero u R
local notation "st" s:arg => (Scheme.pointSmallEtale s).sheafFiber (A:=M)

private theorem isoOfSquare {A B : Type*} [Category* A] [Category* B] {F G : A ⥤ B}
    (e : F ⟶ G) {a b : A} (u : a ⟶ b) [IsIso (e.app a)] [IsIso (e.app b)] [IsIso (G.map u)] :
    IsIso (F.map u) := by
  have w : F.map u=e.app a ≫ G.map u ≫ inv (e.app b) := by
    rw [←Category.assoc,←e.naturality,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  rw [w]
  infer_instance

/-- A torsion coefficient map which is an isomorphism on the geometric
fibre induces an isomorphism on stalks of every compact higher image. -/
theorem compactHigher_fibreMapIso {A D : ModSheaf X R} (u : A ⟶ D)
    (m : ℕ) (pos : 0 < m) (a : m • 𝟙 A=0) (b : m • 𝟙 D=0)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ B)
    (along : ∀ {W : Scheme.{0}} (w : W ⟶ X), (∀ y, f (w y)=s default) →
      IsIso ((pb w).map u)) (d : ℕ) : IsIso ((st s).map ((H d).map u)) := by
  let p := pullback.fst C.p s
  let i := pullback.snd C.j p
  let v := pullback.fst C.j p
  let e := extensionByZeroArithmeticIso (IsPullback.of_hasPullback C.j p) R
  have const (x : (pullback C.j p : Scheme.{0})) : f (v x)=s default := by
    have a := congrArg (fun u : pullback C.j p ⟶ C.Xbar ↦ u x) (pullback.condition (f:=C.j) (g:=p))
    have b := congrArg (fun u : pullback C.p s ⟶ B ↦ u (i x)) (pullback.condition (f:=C.p) (g:=s))
    exact (congrArg (fun u : X ⟶ B ↦ u (v x)) C.obj.ι_π).symm.trans
      ((congrArg C.p a).trans (b.trans (congrArg s (Subsingleton.elim _ default))))
  have : IsIso ((pb v).map u) := along v const
  have h : IsIso (((ex C.j) ⋙ (pb p)).map u) := (NatIso.isIso_map_iff e u).mpr
    (inferInstanceAs (IsIso ((ex i).map ((pb v).map u))))
  have : (ex C.j).Additive := (extensionByZeroAdjunction C.j).left_adjoint_additive
  let θ := stalkToFibreNat (R:=R) C.p s d
  have bc := properBaseChange_of_curves properCurveBaseChange C.p
  have : IsIso (θ.app ((ex C.j).obj A)) := stalkToFibre_isIso_of_stacks095T C.p s bc _ m pos (coefficientAnnihilator_map (ex C.j) a) d
  have : IsIso (θ.app ((ex C.j).obj D)) := stalkToFibre_isIso_of_stacks095T C.p s bc _ m pos (coefficientAnnihilator_map (ex C.j) b) d
  have hh : IsIso ((pb p).map ((ex C.j).map u)) := h
  let Γ := (sheafSections (pullback C.p s).smallEtaleTopology (M)).obj (Opposite.op (baseObject _))
  have : IsIso (((pb p) ⋙ Γ.rightDerived d).map ((ex C.j).map u)) := inferInstanceAs (IsIso ((Γ.rightDerived d).map ((pb p).map ((ex C.j).map u))))
  exact isoOfSquare θ ((ex C.j).map u)

variable (O : B.Opens)
local notation "U" => f ⁻¹ᵁ O
local notation "edge" P:arg => constructibleBoundaryFunctor (R:=R) P
local notation "proj" P:arg A:arg => (openLocalization (R:=R) (Scheme.Opens.ι P) A).g
local notation "eps" P:arg => (extensionByZeroAdjunction (R:=R) (Scheme.Opens.ι P)).counit

private theorem closedHigher_inside (F : ModSheaf X R) (m : ℕ) (pos : 0 < m) (ann : m • 𝟙 F=0)
    (x : B) (inside : x ∈ O) (d : ℕ) :
    IsZero ((geometricStalks B R x).obj ((H d).obj ((edge U).obj F))) := by
  let A := (edge U).obj F
  let s := geometricPoint x
  let Z : ModSheaf X R := 0
  let u : A ⟶ Z := 0
  have iso : IsIso ((st s).map ((H d).map u)) := by
    apply compactHigher_fibreMapIso f C R u m pos (coefficientAnnihilator_map (edge U) ann) ((isZero_zero _).eq_of_src _ _) s _ d
    intro W w fibre
    apply (geometricStalks_conservative.isIso_iff _).mpr
    intro y
    apply (NatIso.isIso_map_iff (arithmeticPullbackStalk w (M) (geometricPoint y)) u).mpr
    let t := geometricPoint y ≫ w
    have on : t default ∈ Set.range (U).ι := by
      rw [Scheme.Opens.range_ι]
      change f (w ((geometricPoint y) default)) ∈ O
      rwa [fibre,geometricPoint_image]
    exact (openLocalization_zero_on_open (U).ι t F on).isIso ((st t).map_isZero (isZero_zero _)) _
  exact ((st s).map_isZero ((H d).map_isZero (isZero_zero _))).of_iso (asIso ((st s).map ((H d).map u)))

private theorem closedHigher_outside (F : ModSheaf X R) (m : ℕ) (pos : 0 < m) (ann : m • 𝟙 F=0)
    (x : B) (outside : x ∉ O) (d : ℕ) :
    IsIso ((geometricStalks B R x).map ((H d).map (proj U F))) := by
  let s := geometricPoint x
  apply compactHigher_fibreMapIso f C R _ m pos ann (coefficientAnnihilator_map (edge U) ann) s _ d
  intro W w fibre
  apply (geometricStalks_conservative.isIso_iff _).mpr
  intro y
  apply (NatIso.isIso_map_iff (arithmeticPullbackStalk w (M) (geometricPoint y)) (proj U F)).mpr
  apply openLocalization_boundary_isIso
  rw [Scheme.Opens.range_ι]
  change f (w ((geometricPoint y) default)) ∉ O
  rwa [fibre,geometricPoint_image]

private def closedProjection (F : ModSheaf X R) (m : ℕ) (pos : 0 < m) (ann : m • 𝟙 F=0) (d : ℕ) :
    (edge O).obj ((H d).obj F) ⟶ (H d).obj ((edge U).obj F) := by
  refine cokernel.desc ((eps O).app _) ((H d).map (proj U F)) ?_
  apply geometricStalks_conservative.jointlyFaithful.map_injective
  intro x
  by_cases inside : x ∈ O
  · exact (closedHigher_inside f C R O F m pos ann x inside d).eq_of_tgt _ _
  · exact (extensionByZero_boundary O.ι _ x (by rwa [Scheme.Opens.range_ι])).eq_of_src _ _

private theorem closedProjection_fac (F : ModSheaf X R) (m : ℕ) (pos : 0 < m) (ann : m • 𝟙 F=0) (d : ℕ) :
    (proj O ((H d).obj F)) ≫ closedProjection f C R O F m pos ann d = (H d).map (proj U F) :=
  cokernel.π_desc _ _ _

private theorem closedProjection_isIso (F : ModSheaf X R) (m : ℕ) (pos : 0 < m) (ann : m • 𝟙 F=0) (d : ℕ) :
    IsIso (closedProjection f C R O F m pos ann d) := by
  apply (geometricStalks_conservative.isIso_iff _).mpr
  intro x
  by_cases h : x ∈ O
  · exact (openLocalization_zero_on_open O.ι (geometricPoint x) _ (by rwa [geometricPoint_image,Scheme.Opens.range_ι])).isIso
      (closedHigher_inside f C R O F m pos ann x h d) _
  · let Φ := geometricStalks B R x
    have : IsIso (Φ.map (proj O ((H d).obj F))) := openLocalization_boundary_isIso O.ι (geometricPoint x) _ (by rwa [geometricPoint_image,Scheme.Opens.range_ι])
    have hv : IsIso (Φ.map (proj O ((H d).obj F)) ≫ Φ.map (closedProjection f C R O F m pos ann d)) := by
      rw [←Φ.map_comp,closedProjection_fac]
      exact closedHigher_outside f C R O F m pos ann x h d
    exact IsIso.of_isIso_comp_left (Φ.map (proj O ((H d).obj F))) _

/-- Closed localization commutes with relative compact cohomology in every
degree, with all arrows of the original torsion diagram. -/
@[no_expose] def compactHigherBoundaryCut {J : Type*} [Category* J] (T : J ⥤ ModSheaf X R)
    (ann : ∀ z, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (T.obj z)=0) (d : ℕ) :
    (T ⋙ (edge U)) ⋙ (H d) ≅ (T ⋙ (H d)) ⋙ (edge O) := by
  choose m pos kill using ann
  let c (z : J) := closedProjection f C R O (T.obj z) (m z) (pos z) (kill z) d
  have hc (z : J) : IsIso (c z) := closedProjection_isIso f C R O _ _ _ _ d
  symm
  refine NatIso.ofComponents (fun z ↦ asIso (c z)) ?_
  intro z w a
  change (edge O).map ((H d).map (T.map a)) ≫ c w = c z ≫ (H d).map ((edge U).map (T.map a))
  apply (cancel_epi (cokernel.π ((eps O).app ((H d).obj (T.obj z))))).mp
  have fac (b : J) : cokernel.π ((eps O).app ((H d).obj (T.obj b))) ≫ c b = (H d).map (proj U (T.obj b)) :=
    closedProjection_fac f C R O _ _ _ _ d
  rw [←Category.assoc,show cokernel.π _ ≫ (edge O).map ((H d).map (T.map a)) =
    (H d).map (T.map a) ≫ cokernel.π _ from cokernel.π_desc ..,Category.assoc,fac,←Category.assoc,fac,←Functor.map_comp,←Functor.map_comp]
  apply congrArg (H d).map
  exact (cokernel.π_desc ..).symm

end DimensionGrowth.EndpointOrthogonality
