/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleCoverOrdinaryShapiro
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierFiniteSupport
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactComponentDegree

/-! The transfer of abelian sheaves down an étale-locally numbered finite cover. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S : Scheme.{0}}
local notation "J" => S.smallEtaleTopology
local notation "Ab" => AddCommGrpCat.{0}
local notation "pt" s:arg => Scheme.pointSmallEtale (geometricPoint s)

/-- Equality of all geometric germs, including every lift into the given
test object, detects equality of abelian sheaf sections. -/
theorem etaleSection_ext_geometric (F : Sheaf (J) Ab) {W : S.Etale} (a b : F.obj.obj (op W))
    (eq : ∀ (s : S) (y : (pt s).fiber.obj W),
      (pt s).toPresheafFiber W y F.obj a = (pt s).toPresheafFiber W y F.obj b) : a = b := by
  let I := Σ s : S, (pt s).fiber.obj W
  have lift (i : I) := ((pt i.1).toPresheafFiber_eq_iff' W i.2 a b).mp (eq i.1 i.2)
  choose U f t ht h using lift
  have cover : Sieve.ofArrows U f ∈ (J) W := by
    apply ((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' S).jointly_reflect_ofArrows_mem _).mpr
    rintro ⟨_,⟨s⟩⟩ y
    exact ⟨⟨s,y⟩,t ⟨s,y⟩,ht ⟨s,y⟩⟩
  let sh := (isSheaf_iff_isSheaf_of_type (J) _).mp ((sheafCompose (J) (forget Ab)).obj F).property
  apply (sh.isSheafFor _ cover).isSeparatedFor.ext
  rintro _ _ ⟨i⟩
  exact h i

variable (V : S.Etale) {T : S.Etale} {I : Type} [Fintype I] (sheet : I → (T ⟶ V))
  (surj : Function.Surjective T.hom) (enum : enumeratesCoverSheets V sheet)
  (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{0})

private def localSheetSum {W Z : S.Etale} (t : Z ⟶ T) (a : Z ⟶ W)
    (u : F.obj.obj (op (V ⨯ W))) : F.obj.obj (op Z) :=
  ∑ i, F.obj.map (prod.lift (t ≫ sheet i) a).op u

private theorem localSheetSum_restrict {W Z Y : S.Etale} (h : Y ⟶ Z) (t : Z ⟶ T) (a : Z ⟶ W)
    (u : F.obj.obj (op (V ⨯ W))) :
    F.obj.map h.op (localSheetSum V sheet F t a u) = localSheetSum V sheet F (h ≫ t) (h ≫ a) u := by
  dsimp only [localSheetSum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Functor.map_comp_apply,← op_comp,prod.comp_lift,Category.assoc]

include enum in
private theorem localSheetSum_independent {W Z : S.Etale} (t t' : Z ⟶ T) (a : Z ⟶ W)
    (u : F.obj.obj (op (V ⨯ W))) : localSheetSum V sheet F t a u = localSheetSum V sheet F t' a u := by
  apply etaleSection_ext_geometric
  intro s y
  let Φ := pt s
  let labels (g : Z ⟶ T) := Equiv.ofBijective _ (enum s (Φ.fiber.map g y))
  let e : I ≃ I := (labels t).trans (labels t').symm
  dsimp only [localSheetSum]
  rw [map_sum,map_sum]
  apply Fintype.sum_equiv e
  intro i
  rw [Φ.toPresheafFiber_w_apply,Φ.toPresheafFiber_w_apply]
  apply congrArg (fun z ↦ Φ.toPresheafFiber _ z F.obj u)
  apply (coverPointProduct Φ V W).injective
  rw [coverPointProduct_apply,coverPointProduct_apply]
  apply Prod.ext
  · change Φ.fiber.map prod.fst (Φ.fiber.map _ y) = Φ.fiber.map prod.fst (Φ.fiber.map _ y)
    rw [← Functor.map_comp_apply,← Functor.map_comp_apply,prod.lift_fst,prod.lift_fst,
      Functor.map_comp_apply,Functor.map_comp_apply]
    exact ((labels t').apply_symm_apply ((labels t) i)).symm
  · change Φ.fiber.map prod.snd (Φ.fiber.map _ y) = Φ.fiber.map prod.snd (Φ.fiber.map _ y)
    rw [← Functor.map_comp_apply,← Functor.map_comp_apply,prod.lift_snd,prod.lift_snd]

include surj enum in
/-- The sheet sum is uniquely characterized by its value after restriction
along every test object equipped with a lift to the splitting cover. -/
theorem existsUnique_finiteCoverTraceSection (W : S.Etale) (u : F.obj.obj (op (V ⨯ W))) :
    ∃! z : F.obj.obj (op W), ∀ (Z : S.Etale) (a : Z ⟶ W) (t : Z ⟶ T),
      F.obj.map a.op z = ∑ i, F.obj.map (prod.lift (t ≫ sheet i) a).op u := by
  let D := Sieve.ofObjects (fun _ : Unit ↦ T) W
  have cover : D ∈ (J) W := coverObject_coversTop T surj W
  let P := F.obj ⋙ forget Ab
  let sh := (isSheaf_iff_isSheaf_of_type (J) _).mp ((sheafCompose (J) (forget Ab)).obj F).property
  let x : Presieve.FamilyOfElements P D.arrows := fun {Z} a ha ↦ localSheetSum V sheet F ha.choose_spec.some a u
  have comp : x.Compatible := by
    intro Z₁ Z₂ Z g₁ g₂ a₁ a₂ ha₁ ha₂ eq
    change F.obj.map g₁.op (localSheetSum V sheet F _ a₁ u) = F.obj.map g₂.op (localSheetSum V sheet F _ a₂ u)
    rw [localSheetSum_restrict,localSheetSum_restrict,eq]
    exact localSheetSum_independent V sheet enum F _ _ _ _
  let z := (sh _ cover).amalgamate x comp
  have hz (Z : S.Etale) (a : Z ⟶ W) (t : Z ⟶ T) : F.obj.map a.op z = localSheetSum V sheet F t a u :=
    ((sh _ cover).valid_glue comp a (show D a from ⟨(),⟨t⟩⟩)).trans (localSheetSum_independent V sheet enum F _ t a u)
  refine ⟨z,hz,?_⟩
  intro z' hz'
  apply (sh.isSeparated _ cover).ext
  rintro Z a ⟨_,⟨t⟩⟩
  exact (hz' Z a t).trans (hz Z a t).symm

/-- The value of the finite-cover transfer on a section. -/
def finiteCoverTraceSection (W : S.Etale) (u : F.obj.obj (op (V ⨯ W))) : F.obj.obj (op W) :=
  (existsUnique_finiteCoverTraceSection V sheet surj enum F W u).exists.choose

theorem finiteCoverTraceSection_restrict {W Z : S.Etale} (a : Z ⟶ W) (t : Z ⟶ T) (u : F.obj.obj (op (V ⨯ W))) :
    F.obj.map a.op (finiteCoverTraceSection V sheet surj enum F W u) =
      ∑ i, F.obj.map (prod.lift (t ≫ sheet i) a).op u :=
  (existsUnique_finiteCoverTraceSection V sheet surj enum F W u).exists.choose_spec _ a t

include surj in
theorem coverSections_ext {W : S.Etale} {x y : F.obj.obj (op W)}
    (eq : ∀ (Z : S.Etale) (a : Z ⟶ W) (_ : Z ⟶ T), F.obj.map a.op x = F.obj.map a.op y) : x = y := by
  let sh := (isSheaf_iff_isSheaf_of_type (J) _).mp ((sheafCompose (J) (forget Ab)).obj F).property
  apply (sh.isSeparated _ (coverObject_coversTop T surj W)).ext
  rintro Z a ⟨_,⟨t⟩⟩
  exact eq Z a t

include sheet surj enum in
/-- The transfer from the direct image of a restricted abelian sheaf is
the sum on the sheets. For the additive presentation of units this sum is
the multiplicative norm. -/
def finiteCoverTrace : (coverDirectImage Ab V).obj (F.over V) ⟶ F := by
  refine ⟨{ app := fun W ↦ AddCommGrpCat.ofHom
              { toFun := finiteCoverTraceSection V sheet surj enum F W.unop
                map_zero' := ?_
                map_add' := ?_ }
            naturality := ?_ }⟩
  · apply coverSections_ext surj F
    intro Z a t
    rw [finiteCoverTraceSection_restrict V sheet surj enum F a t]
    simp
  · intro x y
    apply coverSections_ext surj F
    intro Z a t
    rw [map_add,finiteCoverTraceSection_restrict V sheet surj enum F a t,
      finiteCoverTraceSection_restrict V sheet surj enum F a t,
      finiteCoverTraceSection_restrict V sheet surj enum F a t]
    simp only [map_add,Finset.sum_add_distrib]
  · intro W N h
    apply AddCommGrpCat.hom_ext
    ext u : 1
    change F.obj.obj (op (V ⨯ W.unop)) at u
    apply coverSections_ext surj F
    intro Z a t
    change F.obj.map a.op (finiteCoverTraceSection V sheet surj enum F N.unop (F.obj.map
      (prod.map (𝟙 V) h.unop).op u)) = F.obj.map a.op (F.obj.map h (finiteCoverTraceSection V sheet surj enum F W.unop u))
    rw [← Functor.map_comp_apply]
    change _ = F.obj.map (a ≫ h.unop).op (finiteCoverTraceSection V sheet surj enum F W.unop u)
    rw [finiteCoverTraceSection_restrict V sheet surj enum F a t,
      finiteCoverTraceSection_restrict V sheet surj enum F (a ≫ h.unop) t]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Functor.map_comp_apply,← op_comp,prod.lift_map,Category.comp_id]

/-- Trace commutes with every morphism of abelian coefficients. -/
theorem finiteCoverTrace_natural {G : Sheaf (J) Ab} (h : F ⟶ G) :
    (coverDirectImage Ab V).map (((J).overPullback Ab V).map h) ≫ finiteCoverTrace V sheet surj enum G =
      finiteCoverTrace V sheet surj enum F ≫ h := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  apply AddCommGrpCat.hom_ext
  ext u : 1
  apply coverSections_ext surj G
  intro Z a t
  change G.obj.map a.op (finiteCoverTraceSection V sheet surj enum G W.unop (h.hom.app _ u)) =
    G.obj.map a.op (h.hom.app W (finiteCoverTraceSection V sheet surj enum F W.unop u))
  rw [finiteCoverTraceSection_restrict V sheet surj enum G a t,← h.hom.naturality_apply,
    finiteCoverTraceSection_restrict V sheet surj enum F a t,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (h.hom.naturality_apply _ _).symm

/-- On every geometric germ the transfer evaluates the original section
once at each of the sheets over that germ. -/
theorem finiteCoverTrace_germ (Φ : GrothendieckTopology.Point.{0} (J)) (t : Φ.fiber.obj T) (W : S.Etale)
    (y : Φ.fiber.obj W) (u : F.obj.obj (op (V ⨯ W))) :
    Φ.toPresheafFiber W y F.obj (finiteCoverTraceSection V sheet surj enum F W u) =
      ∑ i, Φ.toPresheafFiber (V ⨯ W)
        ((coverPointProduct Φ V W).symm (Φ.fiber.map (sheet i) t,y)) F.obj u := by
  let z := (coverPointProduct Φ T W).symm (t,y)
  have zz : (Φ.fiber.map prod.fst z,Φ.fiber.map prod.snd z) = (t,y) :=
    (coverPointProduct_apply Φ T W z).symm.trans ((coverPointProduct Φ T W).apply_symm_apply _)
  have fst : Φ.fiber.map prod.fst z = t := congrArg Prod.fst zz
  have snd : Φ.fiber.map prod.snd z = y := congrArg Prod.snd zz
  have eq := congrArg (Φ.toPresheafFiber _ z F.obj)
    (finiteCoverTraceSection_restrict V sheet surj enum F (prod.snd : T ⨯ W ⟶ W) prod.fst u)
  rw [Φ.toPresheafFiber_w_apply,snd,map_sum] at eq
  refine eq.trans (Finset.sum_congr rfl (fun i _ ↦ ?_))
  rw [Φ.toPresheafFiber_w_apply]
  apply congrArg (fun w ↦ Φ.toPresheafFiber (V ⨯ W) w F.obj u)
  apply (coverPointProduct Φ V W).injective
  rw [coverPointProduct_apply,Equiv.apply_symm_apply]
  apply Prod.ext
  · change Φ.fiber.map prod.fst (Φ.fiber.map _ z) = Φ.fiber.map (sheet i) t
    rw [← Functor.map_comp_apply,prod.lift_fst,Functor.map_comp_apply,fst]
  · change Φ.fiber.map prod.snd (Φ.fiber.map _ z) = y
    rw [← Functor.map_comp_apply,prod.lift_snd,snd]

/-- Restriction followed by the cover's direct image, on abelian coefficients. -/
abbrev finiteCoverRestrictionImage := (J).overPullback Ab V ⋙ coverDirectImage Ab V

private instance : (finiteCoverRestrictionImage V).PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩

include surj enum in
theorem finiteCoverRestrictionImage_shortExact (C : ShortComplex (Sheaf (J) Ab)) (h : C.ShortExact) :
    (C.map (finiteCoverRestrictionImage V)).ShortExact := by
  have : PreservesColimitsOfSize.{0,0} ((J).overPullback Ab V) := (coverRestrictionAdjunction Ab V).leftAdjoint_preservesColimits
  have : PreservesLimitsOfSize.{0,0} (coverDirectImage Ab V) := (coverRestrictionAdjunction Ab V).rightAdjoint_preservesLimits
  have : PreservesFiniteColimits (coverDirectImage Ab V) := coverDirectImage_preservesFiniteColimits V sheet surj enum
  exact h.map_of_exact (finiteCoverRestrictionImage V)

/-- Every connecting homomorphism commutes with the transfer on its directly
imaged sequence. This includes the Kummer boundary at the level of actual
small étale sheaves. -/
theorem finiteCoverTrace_boundary (C : ShortComplex (Sheaf (J) Ab)) (hC : C.ShortExact)
    (n : ℕ) (x : Sheaf.H.{0} ((finiteCoverRestrictionImage V).obj C.X₃) n) :
    Sheaf.H.δ hC n (n+1) rfl (Sheaf.H.map (finiteCoverTrace V sheet surj enum C.X₃) n x) =
      Sheaf.H.map (finiteCoverTrace V sheet surj enum C.X₁) (n+1)
        (Sheaf.H.δ (finiteCoverRestrictionImage_shortExact V sheet surj enum C hC) n (n+1) rfl x) := by
  let φ : C.map (finiteCoverRestrictionImage V) ⟶ C := ShortComplex.homMk
    (finiteCoverTrace V sheet surj enum C.X₁) (finiteCoverTrace V sheet surj enum C.X₂)
    (finiteCoverTrace V sheet surj enum C.X₃) (finiteCoverTrace_natural V sheet surj enum _ C.f).symm
    (finiteCoverTrace_natural V sheet surj enum _ C.g).symm
  exact Sheaf.H.δ_naturality n (n+1) rfl (finiteCoverRestrictionImage_shortExact V sheet surj enum C hC) hC φ x

variable (two : IsUnit (2 : Γ(S,⊤)))
local notation "D" => finiteCoverRestrictionImage V
local notation "κ" => smallKummerComplex S 2
local notation "exactκ" => smallKummer_shortExact S 2 (by decide) two

/-- The Kummer class in the direct-image sheaves of the covering object. -/
def finiteCoverModTwoChern : Sheaf.H.{0} ((D).obj (etaleUnits S)) 1 →+
    Sheaf.H.{0} ((D).obj (constantModTwoAbelian S)) 2 :=
  (Sheaf.H.map ((D).map (etaleModTwoRootsIso S two).inv) 2).comp
    (Sheaf.H.δ (finiteCoverRestrictionImage_shortExact V sheet surj enum (κ) (exactκ)) 1 2 rfl)

/-- The component-sum transfer of a mod-two Kummer class is the Kummer
class of the multiplicative transfer of its Picard class. -/
theorem finiteCoverTrace_modTwoChern (a : Sheaf.H.{0} ((D).obj (etaleUnits S)) 1) :
    Sheaf.H.map (finiteCoverTrace V sheet surj enum (constantModTwoAbelian S)) 2
      (finiteCoverModTwoChern V sheet surj enum two a) =
      modTwoChernClass S two (Sheaf.H.map (finiteCoverTrace V sheet surj enum (etaleUnits S)) 1 a) := by
  let root := (etaleModTwoRootsIso S two).inv
  let h := finiteCoverTrace_natural V sheet surj enum _ root
  change Sheaf.H.map (finiteCoverTrace V sheet surj enum _) 2 (Sheaf.H.map ((D).map root) 2 _) =
    Sheaf.H.map root 2 (Sheaf.H.δ (exactκ) 1 2 rfl _)
  let δ := Sheaf.H.δ (finiteCoverRestrictionImage_shortExact V sheet surj enum (κ) (exactκ)) 1 2 rfl a
  have q := congrArg (fun z : (D).obj (etaleRoots S 2) ⟶ constantModTwoAbelian S ↦ Sheaf.H.map z 2 δ) h
  exact (Sheaf.H.map_comp_apply ((D).map root) (finiteCoverTrace V sheet surj enum _) δ).symm.trans
    (q.trans ((Sheaf.H.map_comp_apply (finiteCoverTrace V sheet surj enum _) root δ).trans
      (congrArg (Sheaf.H.map root 2) (finiteCoverTrace_boundary V sheet surj enum (κ) (exactκ) 1 a).symm)))

/-- After normalization by degree on the base curve, the cohomological
sheet sum on a covering Kummer class is the parity of its Picard norm's degree. -/
theorem finiteCoverTrace_modTwoDegree (deg : Sheaf.H.{0} (etaleUnits S) 1 →+ ℤ)
    {P : Sheaf.H.{0} (etaleUnits S) 1} (one : deg P = 1)
    (divide : ∀ z, deg z = 0 → ∃ w, 2 • w = z)
    (brauer : ∀ z : Sheaf.H.{0} (etaleUnits S) 2, 2 • z = 0 → z = 0)
    (a : Sheaf.H.{0} ((D).obj (etaleUnits S)) 1) :
    modTwoTopDegree S two deg one divide brauer (Sheaf.H.map (finiteCoverTrace V sheet surj enum
      (constantModTwoAbelian S)) 2 (finiteCoverModTwoChern V sheet surj enum two a)) =
      (deg (Sheaf.H.map (finiteCoverTrace V sheet surj enum (etaleUnits S)) 1 a) : ZMod 2) := by
  rw [finiteCoverTrace_modTwoChern,modTwoTopDegree_chern]

end DimensionGrowth.EtaleCompactSections
