/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFinitePunctureLocalization
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierFiniteSupport

/-! Sections of a coproduct of distinct closed-point skyscrapers have
finite support on any quasi-compact étale test object. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} {ι Ω : Type} [Field Ω] [IsSepClosed Ω]
  (p : ι → (Spec (.of Ω) ⟶ X)) (A : ι → AddCommGrpCat.{0})
local notation "D" => fun i ↦ (Scheme.pointSmallEtale (p i)).skyscraperSheaf (A i)
local notation "F" => ∐ (D)

attribute [local instance] etaleAbelianCoproduct

/-- Discard all skyscraper summands outside the indicated finite set. -/
def skyscraperSumTruncate (s : Finset ι) : F ⟶ F := by
  classical
  exact Sigma.desc fun i ↦ if i ∈ s then Sigma.ι (D) i else 0

local notation "e" => skyscraperSumTruncate p A

/-- Include a finite subsum of the skyscraper coproduct. -/
def skyscraperSubsumInclusion (s : Finset ι) : (∐ fun i : s ↦ (D) i.val) ⟶ F :=
  Sigma.desc fun i ↦ Sigma.ι (D) i.val

def skyscraperSubsumProjection (s : Finset ι) : F ⟶ (∐ fun i : s ↦ (D) i.val) := by
  classical
  exact Sigma.desc fun i ↦ if h : i ∈ s then Sigma.ι (fun j : s ↦ (D) j.val) ⟨i,h⟩ else 0

theorem skyscraperSubsum_retract (s : Finset ι) :
    skyscraperSubsumInclusion p A s ≫ skyscraperSubsumProjection p A s = 𝟙 _ := by
  classical
  apply Sigma.hom_ext
  intro i
  simp [skyscraperSubsumInclusion,skyscraperSubsumProjection,i.property]

instance (s : Finset ι) : Mono (skyscraperSubsumInclusion p A s) :=
  mono_of_mono_fac (skyscraperSubsum_retract p A s)

theorem skyscraperSubsum_project_include (s : Finset ι) :
    skyscraperSubsumProjection p A s ≫ skyscraperSubsumInclusion p A s = e s := by
  classical
  apply Sigma.hom_ext
  intro i
  by_cases h : i ∈ s <;> simp [skyscraperSubsumInclusion,skyscraperSubsumProjection,skyscraperSumTruncate,h]

theorem skyscraperSumTruncate_comp {s t : Finset ι} (h : s ⊆ t) : e s ≫ e t = e s := by
  classical
  apply Sigma.hom_ext
  intro i
  by_cases hi : i ∈ s
  · simp [skyscraperSumTruncate,hi,h hi]
  · simp [skyscraperSumTruncate,hi]

variable [∀ i, IsClosedImmersion (p i)]

private theorem truncate_on_stalk {L : Type} [Field L] [IsSepClosed L] (v : Spec (.of L) ⟶ X)
    (s : Finset ι) (off : ∀ i ∉ s, v default ∉ Set.range (p i)) :
    (Scheme.pointSmallEtale v).sheafFiber.map (e s) = 𝟙 _ := by
  classical
  let G := (Scheme.pointSmallEtale v).sheafFiber (A := AddCommGrpCat.{0})
  apply (isColimitOfPreserves G (coproductIsCoproduct (D))).hom_ext
  rintro ⟨i⟩
  change G.map (Sigma.ι (D) i) ≫ G.map (e s) = G.map (Sigma.ι (D) i) ≫ 𝟙 _
  by_cases hi : i ∈ s
  · rw [← G.map_comp]
    simp [skyscraperSumTruncate,hi]
  · exact (closedPoint_skyscraper_off (p i) (A i) v (off i hi)).eq_of_src _ _

/-- Quasi-compactness gives a single finite support for an actual
section of the sheaf coproduct, including over disconnected test objects. -/
theorem skyscraperSum_section_finiteSupport
    (distinct : Function.Injective fun i ↦ p i (default : Spec (.of Ω)))
    (U : X.Etale) [CompactSpace U.left] (z : (F).obj.obj (op U)) :
    ∃ s : Finset ι, (e s).hom.app (op U) z = z := by
  classical
  have atPoint (x : U.left) : ∃ (s : Finset ι) (W : X.Etale) (j : W ⟶ U),
      x ∈ Set.range j.left ∧ (F).obj.map j.op ((e s).hom.app (op U) z) = (F).obj.map j.op z := by
    let v := geometricPoint x ≫ U.hom
    let P := Scheme.pointSmallEtale v
    let y : P.fiber.obj U := Over.homMk (geometricPoint x) rfl
    have some (s : Finset ι) (hs : ∀ i ∉ s, v default ∉ Set.range (p i)) :
        ∃ (W : X.Etale) (j : W ⟶ U), x ∈ Set.range j.left ∧
          (F).obj.map j.op ((e s).hom.app (op U) z) = (F).obj.map j.op z := by
      let germ := P.toPresheafFiber U y (F).obj
      have eq : P.sheafFiber.map (e s) (germ z) = germ ((e s).hom.app (op U) z) :=
        ConcreteCategory.congr_hom (P.toPresheafFiber_naturality (e s).hom U y) z
      have idmap : P.sheafFiber.map (e s) = 𝟙 _ := truncate_on_stalk p A v s hs
      rw [idmap] at eq
      obtain ⟨W,j,w,hw,hz⟩ := (P.toPresheafFiber_eq_iff' U y _ _).mp eq.symm
      let ξ : Spec (.of (SeparableClosure (U.left.residueField x))) := default
      refine ⟨W,j,⟨w.left ξ,?_⟩,hz⟩
      exact (congrArg (fun l : P.fiber.obj U ↦ l.left ξ) hw).trans (geometricPoint_image x)
    by_cases meet : ∃ i, v default = p i default
    · obtain ⟨i,hi⟩ := meet
      refine ⟨{i},some _ ?_⟩
      rintro j hj ⟨w,hw⟩
      obtain rfl := Subsingleton.elim w default
      exact hj (Finset.mem_singleton.mpr (distinct (hw.trans hi)))
    · refine ⟨∅,some _ ?_⟩
      rintro j _ ⟨w,hw⟩
      obtain rfl := Subsingleton.elim w default
      exact meet ⟨j,hw.symm⟩
  choose support W j point fixed using atPoint
  have openRange (x : U.left) : IsOpen (Set.range (j x).left) := by
    have : Etale ((j x).left ≫ U.hom) := by
      rw [MorphismProperty.Over.w]
      exact (W x).prop
    have : Etale (j x).left := Etale.of_comp _ U.hom
    exact (j x).left.isOpenMap.isOpen_range
  obtain ⟨k,hk⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ Set.range (j x).left)
    openRange (fun x _ ↦ Set.mem_iUnion.mpr ⟨x,point x⟩)
  let s := k.biUnion support
  let V (x : k) := W x.val
  let f (x : k) : V x ⟶ U := j x.val
  have cover : Sieve.ofArrows V f ∈ X.smallEtaleTopology U := by
    apply (covering_iff _).mpr
    intro x
    obtain ⟨i,hi,w,hw⟩ := Set.mem_iUnion₂.mp (hk (Set.mem_univ x))
    exact ⟨V ⟨i,hi⟩,f ⟨i,hi⟩,w,Sieve.ofArrows_mk V f (⟨i,hi⟩ : k),hw⟩
  let sh := (isSheaf_iff_isSheaf_of_type X.smallEtaleTopology _).mp
    ((sheafCompose X.smallEtaleTopology (forget AddCommGrpCat.{0})).obj (F)).property
  refine ⟨s,(sh.isSheafFor _ cover).isSeparatedFor.ext ?_⟩
  rintro _ _ ⟨i⟩
  have small := fixed i.val
  have tr := skyscraperSumTruncate_comp p A (s := support i.val) (t := s)
    (fun _ h ↦ Finset.mem_biUnion.mpr ⟨i.val,i.property,h⟩)
  change (F).obj.map (f i).op ((e s).hom.app _ z) = _
  let r := (F).obj.map (f i).op
  calc
    r ((e s).hom.app _ z) = (e s).hom.app _ (r z) := ((e s).hom.naturality_apply _ _).symm
    _ = (e s).hom.app _ (r ((e (support i.val)).hom.app _ z)) := congrArg _ small.symm
    _ = r ((e s).hom.app _ ((e (support i.val)).hom.app _ z)) := (e s).hom.naturality_apply _ _
    _ = r ((e (support i.val)).hom.app _ z) :=
      congrArg (fun m : F ⟶ F ↦ r (m.hom.app (op U) z)) tr
    _ = r z := small

end DimensionGrowth.EtaleCompactSections
