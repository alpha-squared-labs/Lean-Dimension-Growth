/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierPicard

/-! At a geometric point in the image of a preimmersion, regular units
surject onto the stalk of the direct image of the units. The statement
at the geometric generic point kills the stalk of the Cartier quotient. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A regular unit on a preimmersed scheme lifts, near each specified
point, to a regular unit on an open of the ambient scheme. -/
theorem preimmersion_local_unit {T S : Scheme.{0}} (g : T ⟶ S) [IsPreimmersion g]
    (q : T) (u : Γ(T,⊤)ˣ) :
    ∃ (W : S.Opens) (_ : g q ∈ W) (b : Γ(S,W)ˣ),
      g.app W b.val = T.presheaf.map (homOfLE (show g ⁻¹ᵁ W ≤ ⊤ from le_top)).op u.val := by
  obtain ⟨b,hb⟩ := g.stalkMap_surjective q (T.presheaf.germ ⊤ q trivial u.val)
  have bu : IsUnit b := isUnit_of_map_unit (g.stalkMap q).hom _ (hb ▸ u.isUnit.map _)
  obtain ⟨U,hU,a,ha⟩ := S.presheaf.exists_germ_eq b
  obtain ⟨A,j,hA,hunit⟩ := S.toRingedSpace.isUnit_res_of_isUnit_germ U a (g q) hU (ha ▸ bu)
  let b' := hunit.unit
  have equal : T.presheaf.germ (g ⁻¹ᵁ A) q hA (g.app A b'.val) = T.presheaf.germ ⊤ q trivial u.val := by
    rw [← g.germ_stalkMap_apply]
    change g.stalkMap q (S.presheaf.germ A (g q) hA (S.presheaf.map j.op a)) = _
    rw [S.presheaf.germ_res_apply,ha,hb]
  obtain ⟨N,hN,iA,it,eN⟩ := T.presheaf.germ_eq q hA trivial _ _ equal
  obtain ⟨E,hE,hEN⟩ := g.isEmbedding.isInducing.isOpen_iff.mp N.isOpen
  let W : S.Opens := ⟨E,hE⟩ ⊓ A
  have hW : g q ∈ W := ⟨by change q ∈ g ⁻¹' E; rwa [hEN],hA⟩
  let wa : W ⟶ A := homOfLE inf_le_right
  have hWN : g ⁻¹ᵁ W ≤ N := fun z hz ↦ by
    change z ∈ (N : Set T)
    rw [← hEN]
    exact hz.1
  let wN := homOfLE hWN
  refine ⟨W,hW,Units.map (S.presheaf.map wa.op).hom.toMonoidHom b',?_⟩
  change (S.presheaf.map wa.op ≫ g.app W) b'.val = _
  rw [g.naturality]
  change T.presheaf.map ((Opens.map g.base).map wa).op (g.app A b'.val) = _
  have eq := congrArg (T.presheaf.map wN.op) eN
  rw [← Functor.map_comp_apply,← Functor.map_comp_apply] at eq
  rw [show iA.op ≫ wN.op = ((Opens.map g.base).map wa).op from Subsingleton.elim _ _,
    show it.op ≫ wN.op = (homOfLE (show g ⁻¹ᵁ W ≤ ⊤ from le_top)).op from Subsingleton.elim _ _] at eq
  exact eq

/-- The lifted ambient section and the old section agree after pullback
to any test scheme whose image lies in the lifting neighbourhood. -/
private theorem pull_unit_square {D T V S : Scheme.{0}} (m : D ⟶ T) (g : T ⟶ S)
    (l : D ⟶ V) (j : V ⟶ S) (comm : m ≫ g = l ≫ j)
    (W : S.Opens) (hW : ⊤ ≤ j ⁻¹ᵁ W) (b : Γ(S,W)ˣ) (u : Γ(T,⊤)ˣ)
    (eq : g.app W b.val = T.presheaf.map (homOfLE le_top).op u.val) :
    l.appTop (j.appLE W ⊤ hW b.val) = m.appTop u.val := by
  have hmg : ⊤ ≤ m ⁻¹ᵁ (g ⁻¹ᵁ W) := by
    intro z _
    change g (m z) ∈ W
    have h : g (m z) = j (l z) := congrArg (fun t : D ⟶ S ↦ t z) comm
    rw [h]
    exact hW (show l z ∈ (⊤ : V.Opens) from trivial)
  have hor : j.appLE W ⊤ hW ≫ l.appTop = g.app W ≫ m.appLE (g ⁻¹ᵁ W) ⊤ hmg := by
    change j.appLE W ⊤ hW ≫ l.app ⊤ = _
    have congrLE {a a' : D ⟶ S} (h : a = a') (h₁ : ⊤ ≤ a ⁻¹ᵁ W) (h₂ : ⊤ ≤ a' ⁻¹ᵁ W) :
        a.appLE W ⊤ h₁ = a'.appLE W ⊤ h₂ := by subst a'; rfl
    rw [l.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, ← Scheme.Hom.comp_appLE]
    exact congrLE comm.symm _ _
  change (j.appLE W ⊤ hW ≫ l.appTop) b.val = _
  rw [hor,CommRingCat.comp_apply,eq,← CommRingCat.comp_apply,m.map_appLE]
  exact congrArg (fun t : Γ(T,⊤) ⟶ Γ(D,⊤) ↦ t u.val) m.app_eq_appLE.symm

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsPreimmersion f]
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ X)
local notation "Φ" => Scheme.pointSmallEtale (p ≫ f)
local notation "F" => etaleUnits Y
local notation "target" => ((etaleBaseChange f).sheafPushforwardContinuous AddCommGrpCat.{0}
  Y.smallEtaleTopology X.smallEtaleTopology).obj (etaleUnits X)

/-- Pointwise surjectivity of the regular-to-generic unit map wherever
the geometric point factors through the preimmersion. -/
theorem etaleUnitsRestriction_stalkSurjective :
    Function.Surjective (((Φ).sheafFiber (A := AddCommGrpCat.{0})).map (etaleUnitsRestriction f)) := by
  intro z
  obtain ⟨U,x,u,rfl⟩ := (Φ).toPresheafFiber_jointly_surjective (P := (target).obj) z
  let g := pullback.fst U.hom f
  change Additive Γ(pullback U.hom f,⊤)ˣ at u
  let q : Spec (.of Ω) ⟶ pullback U.hom f := pullback.lift x.left p (Over.w x)
  obtain ⟨W,hw,b,hb⟩ := preimmersion_local_unit g (q default) u.toMul
  have qg : q ≫ g = x.left := pullback.lift_fst .. 
  have hx : Set.range x.left ⊆ Set.range W.ι := by
    intro w hw'
    obtain ⟨v,rfl⟩ := hw'
    rw [Scheme.Opens.range_ι]
    have vp : v = (default : Spec (.of Ω)) := @Subsingleton.elim (Spec (.of Ω)) inferInstance v _
    rw [vp,← qg,Scheme.Hom.comp_apply]
    exact hw
  let lift := IsOpenImmersion.lift W.ι x.left hx
  let V := Scheme.Etale.mk (W.ι ≫ U.hom)
  let a : V ⟶ U := MorphismProperty.Over.homMk W.ι rfl
  let y : (Φ).fiber.obj V := Over.homMk lift (by
    change lift ≫ W.ι ≫ U.hom = p ≫ f
    rw [← Category.assoc,IsOpenImmersion.lift_fac]
    exact Over.w x)
  have hy : (Φ).fiber.map a y = x :=
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac W.ι x.left hx)
  have hW : ⊤ ≤ W.ι ⁻¹ᵁ W := fun w _ ↦ w.property
  let v := Additive.ofMul (Units.map (W.ι.appLE W ⊤ hW).hom.toMonoidHom b)
  have res : (etaleUnitsRestriction f).hom.app (op V) v = (target).obj.map a.op u := by
    apply Units.ext
    let m := ((etaleBaseChange f).map a).left
    let l := pullback.fst V.hom f
    exact pull_unit_square m g l W.ι (pullback.lift_fst ..) W hW b u.toMul hb
  refine ⟨(Φ).toPresheafFiber V y (F).obj v,?_⟩
  change (Φ).presheafFiber.map (etaleUnitsRestriction f).hom _ = _
  rw [(Φ).toPresheafFiber_naturality_apply,res,(Φ).toPresheafFiber_w_apply,hy]

/-- The cokernel of unit restriction vanishes at each point over the preimmersion. -/
theorem unitRestrictionCokernel_isZero :
    IsZero (((Φ).sheafFiber (A := AddCommGrpCat.{0})).obj (cokernel (etaleUnitsRestriction f))) := by
  let A := (Φ).sheafFiber (A := AddCommGrpCat.{0})
  have : Epi (A.map (etaleUnitsRestriction f)) :=
    (AddCommGrpCat.epi_iff_surjective _).mpr (etaleUnitsRestriction_stalkSurjective f p)
  exact (isZero_cokernel_of_epi (A.map (etaleUnitsRestriction f))).of_iso
    (PreservesCokernel.iso A (etaleUnitsRestriction f))

/-- The Cartier divisor sheaf of an integral scheme has zero stalk at
the geometric generic point, without an affineness hypothesis. -/
theorem etaleCartier_genericStalk_isZero (C : Scheme.{0}) [IsIntegral C] :
    IsZero (((Scheme.pointSmallEtale (geometricPoint (genericPoint C))).sheafFiber
      (A := AddCommGrpCat.{0})).obj (etaleCartierSequence C).X₃) := by
  let x := genericPoint C
  let q := Spec.map (CommRingCat.ofHom (algebraMap (C.residueField x) (SeparableClosure (C.residueField x))))
    ≫ Spec.map (C.residue x)
  have h : geometricPoint x = q ≫ genericInclusion C := by
    change _ ≫ Spec.map (C.residue x) ≫ C.fromSpecStalk x =
      (_ ≫ Spec.map (C.residue x)) ≫ C.fromSpecStalk x
    rw [Category.assoc]
  change IsZero (((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber
    (A := AddCommGrpCat.{0})).obj (cokernel (etaleUnitsRestriction (genericInclusion C))))
  rw [h]
  exact unitRestrictionCokernel_isZero (genericInclusion C) q

end DimensionGrowth.EtaleCompactSections
