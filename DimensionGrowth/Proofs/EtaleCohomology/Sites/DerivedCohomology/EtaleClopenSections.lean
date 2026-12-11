/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilModTwoTorsionCover
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.MorphismProperty

/-! Selecting a section of an étale module sheaf on an open and closed
subscheme. A finite étale graph gives the Kronecker delta used in the
product of two permutation coefficient systems. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Classical
namespace DimensionGrowth.EtaleCompactSections
variable {S : Scheme.{0}} {R : Type} [CommRing R] (F : Sheaf S.smallEtaleTopology (ModuleCat.{0} R))
  {U : S.Etale} (L : Set U.left) (cl : IsClopen L)
set_option quotPrecheck false
local notation "J" => S.smallEtaleTopology
local notation "Pre" => F.obj ⋙ forget (ModuleCat.{0} R)

theorem emptySections_subsingleton (W : S.Etale) (h : IsEmpty W.left) :
    Subsingleton (F.obj.obj (op W)) := by
  apply subsingleton_of_forall_eq 0
  intro z
  refine F.isSeparated W ⊥ ?_ z 0 ?_
  · exact not_not.mp (fun n ↦ h.false ((bot_not_cover_iff W).mp n).some)
  · intro _ _ hm
    exact hm.elim

/-- The cover consists of all étale arrows whose image lies on one
specified side of the partition. -/
def clopenSieve : Sieve U where
  arrows {W} f := (∀ x : W.left, f.left x ∈ L) ∨ (∀ x : W.left, f.left x ∉ L)
  downward_closed := by
    intro W T f h g
    exact h.imp (fun y x ↦ y (g.left x)) (fun y x ↦ y (g.left x))

include cl in
theorem clopenSieve_mem : clopenSieve L ∈ (J) U := by
  apply (covering_iff _).mpr
  intro x
  by_cases h : x ∈ L
  · let T : U.left.Opens := ⟨L,cl.isOpen⟩
    let f : Scheme.Etale.mk (T.ι ≫ U.hom) ⟶ U := MorphismProperty.Over.homMk T.ι
    exact ⟨_,f,⟨x,h⟩,Or.inl (fun a ↦ a.property),rfl⟩
  · let T : U.left.Opens := ⟨Lᶜ,cl.isClosed.isOpen_compl⟩
    let f : Scheme.Etale.mk (T.ι ≫ U.hom) ⟶ U := MorphismProperty.Over.homMk T.ι
    exact ⟨_,f,⟨x,h⟩,Or.inr (fun a ↦ a.property),rfl⟩

variable (z : F.obj.obj (op U))

/-- On the clopen part retain the specified section. On its complement
the value is zero. -/
def clopenFamily : Presieve.FamilyOfElements Pre (clopenSieve L).arrows :=
  fun {W} f _ ↦ if ∀ x : W.left, f.left x ∈ L then F.obj.map f.op z else 0

theorem clopenFamily_compatible : (clopenFamily F L z).Compatible := by
  intro W Y T g h f j hf hj eq
  let pf := ∀ x : W.left, f.left x ∈ L
  let pj := ∀ x : Y.left, j.left x ∈ L
  have value (x : T.left) : f.left (g.left x) = j.left (h.left x) :=
    congrArg (fun u : T ⟶ U ↦ u.left x) eq
  change F.obj.map g.op (if pf then F.obj.map f.op z else 0) =
    F.obj.map h.op (if pj then F.obj.map j.op z else 0)
  by_cases a : pf <;> by_cases b : pj
  · simp only [a,b,ite_true,← Functor.map_comp_apply,← op_comp,eq]
  · exact (emptySections_subsingleton F T ⟨fun x ↦ hj.resolve_left b (h.left x) ((value x) ▸ a (g.left x))⟩).elim _ _
  · exact (emptySections_subsingleton F T ⟨fun x ↦ hf.resolve_left a (g.left x) ((value x).symm ▸ b (h.left x))⟩).elim _ _
  · simp only [a,b,ite_false,map_zero]

include cl in
theorem exists_clopenSection : ∃ v : F.obj.obj (op U), ∀ {W : S.Etale} (f : W ⟶ U),
    ((∀ x : W.left, f.left x ∈ L) → F.obj.map f.op v = F.obj.map f.op z) ∧
    ((∀ x : W.left, f.left x ∉ L) → F.obj.map f.op v = 0) := by
  let sheaf := (isSheaf_iff_isSheaf_of_type (J) Pre).mp
    ((sheafCompose J (forget (ModuleCat.{0} R))).obj F).property
  obtain ⟨v,hv,_⟩ := sheaf (clopenSieve L) (clopenSieve_mem L cl) (clopenFamily F L z) (clopenFamily_compatible F L z)
  refine ⟨v,fun {W} f ↦ ⟨fun h ↦ (hv f (Or.inl h)).trans (ite_eq_left h),fun h ↦ ?_⟩⟩
  by_cases pos : ∀ x : W.left, f.left x ∈ L
  · exact (emptySections_subsingleton F W ⟨fun x ↦ h x (pos x)⟩).elim _ _
  · exact (hv f (Or.inr h)).trans (ite_eq_right pos)

variable (U V : S.Etale)

/-- The product on the small étale site has the usual scheme fibre product square. -/
theorem coverProduct_isPullback :
    IsPullback (prod.fst : U ⨯ V ⟶ U).left (prod.snd : U ⨯ V ⟶ V).left U.hom V.hom := by
  let u := Scheme.Etale.forget S
  exact Over.isPullback_of_binaryFan_isLimit _
    ((isLimitMapConeBinaryFanEquiv u _ _) (isLimitOfPreserves u (prodIsProd U V)))

/-- The graph of a section is open and closed inside the base-changed
finite étale cover, including on disconnected tests. -/
theorem coverGraph_isClopen [IsFinite V.hom] (a : U ⟶ V) :
    IsClopen (Set.range (prod.lift (𝟙 U) a).left) := by
  let g := (prod.lift (𝟙 U) a).left
  let π := (prod.fst : U ⨯ V ⟶ U).left
  have : IsFinite π := MorphismProperty.of_isPullback (P := @IsFinite) (coverProduct_isPullback U V).flip inferInstance
  have eg : g ≫ π = 𝟙 U.left := congrArg (fun f : U ⟶ U ↦ f.left) (prod.lift_fst (𝟙 U) a)
  have : IsClosedImmersion (g ≫ π) := eg ▸ inferInstanceAs (IsClosedImmersion (𝟙 U.left))
  have : IsClosedImmersion g := IsClosedImmersion.of_comp g π
  exact ⟨g.isClosedMap.isClosed_range, g.isOpenMap.isOpen_range⟩

end DimensionGrowth.EtaleCompactSections
