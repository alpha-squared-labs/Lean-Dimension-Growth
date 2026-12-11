/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFourParentCount
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFanoCharts
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.DualGrassmannCharts
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Algebra.MvPolynomial.Degrees

/-! The four-spaces of the sevenfold count with large Gauss image, in their original Grassmann charts. A
one-dimensional fibre through a point on the open gives four parameters
for the spaces meeting the open. A triple of normals adds twelve parameters. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

abbrev FourSpacePivot := Fin 5 ⊕ Fin 4 ≃ Fin 9

def sevenfoldFourSpaceFibre {k : Type} [Field k] (e : FourSpacePivot) (F : Poly k 9) (x : Vec k 9) :
    Set (Vec k 20) :=
  {w | x ∈ chartSection e w ∧ ∀ y ∈ chartSection e w, eval y F = 0}

/-- The geometric pointwise obligation in the large Gauss image case.
The same proper homogeneous cut serves all points and charts. -/
def sevenfoldFourSpacePointGeometry (K : Type) [Field K] : Prop :=
  ∃ D : ℕ, ∀ F : Poly K 9, geoForm 3 F → ¬singularCodim F 1 → 8 ≤ effective F →
    6 ≤ affineDim (gaussCone (geometric F)) →
    ∃ (r : ℕ) (H : Poly (Alg K) 9), 0 < r ∧ r ≤ D ∧ H.IsHomogeneous r ∧ ¬geometric F ∣ H ∧
      ∀ x : Vec (Alg K) 9, eval x (geometric F) = 0 → eval x H ≠ 0 → ∀ e : FourSpacePivot,
        dimAtMost (sevenfoldFourSpaceFibre e (geometric F) x) 1

variable {k : Type} [Field k]

private def fourSpaceTest (F : Poly k 9) (e : FourSpacePivot) (u : Fin 5 → Fin 4) :
    Poly k (20+9) := aeval (sectionTestCoords e (fun i ↦ ((u i).val : k))) F

private def fourSpaceIncidence (F H : Poly k 9) (e : FourSpacePivot) : Chart k (20+9) :=
  (pointIncidenceChart e (Fin.castAdd 9) (Fin.natAdd 20)).meet
    ⟨Finset.univ.toList.map (fourSpaceTest F e),[rename (Fin.natAdd 20) H]⟩

private theorem fourSpaceIncidence_mem [CharZero k] {F : Poly k 9} (hom : F.IsHomogeneous 3)
    (H : Poly k 9) (e : FourSpacePivot) (w : Vec k 20) (x : Vec k 9) :
    Fin.append w x ∈ (fourSpaceIncidence F H e).carrier ↔
      w ∈ sevenfoldFourSpaceFibre e F x ∧ eval x H ≠ 0 := by
  have val (u : Fin 5 → Fin 4) : eval (Fin.append w x) (fourSpaceTest F e u) =
      eval (chartSectionMap e w (fun i ↦ ((u i).val:k))) F := by
    change aeval (R := k) (Fin.append w x) (aeval _ F) = _
    rw [comp_aeval_apply,MvPolynomial.aeval_eq_eval]
    exact congrArg (fun y : Vec k 9 ↦ eval y F) (funext (testCoords_value e w x _))
  rw [fourSpaceIncidence,Chart.meet_mem,pointIncidenceChart_mem,
    show Fin.append w x ∘ Fin.castAdd 9 = w from funext (Fin.append_left w x),
    show Fin.append w x ∘ Fin.natAdd 20 = x from funext (Fin.append_right w x)]
  simp only [Chart.carrier,Set.mem_ofPred_eq,List.forall_mem_map,Finset.mem_toList,Finset.mem_univ,true_implies,
    List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,eval_rename,val,
    show Fin.append w x ∘ Fin.natAdd 20 = x from funext (Fin.append_right w x)]
  constructor
  · rintro ⟨mem,grid,nz⟩
    refine ⟨⟨mem,?_⟩,nz⟩
    let J := chartSectionMap e w
    have zero : linearPullback J F = 0 := by
      by_contra ne
      obtain ⟨u,hit⟩ := boundedPolynomialValue _ ne (homogeneous_linearPullback J hom).totalDegree_le
      exact hit ((eval_linearPullback ..).trans (grid u))
    intro y hy
    obtain ⟨v,rfl⟩ := (chartSectionMap_range e w).ge hy
    exact (eval_linearPullback J v F).symm.trans (zero ▸ map_zero _)
  · exact fun ⟨⟨mem,van⟩,nz⟩ ↦ ⟨mem,fun u ↦ van _ (chartVector_mem e w _),nz⟩

theorem sevenfold_fourSpaceFibre_chart [CharZero k] {F : Poly k 9} (hom : F.IsHomogeneous 3)
    (e : FourSpacePivot) (x : Vec k 9) : ∃ U : Chart k 20, U.carrier = sevenfoldFourSpaceFibre e F x := by
  obtain ⟨U,mem⟩ := fixedTailChart (fourSpaceIncidence F 1 e) x
  refine ⟨U,Set.ext fun w ↦ ?_⟩
  rw [mem,fourSpaceIncidence_mem hom]
  simp

private theorem fourSpaceIncidence_bounded {F H : Poly k 9} (hom : F.IsHomogeneous 3) {D : ℕ}
    (degree : H.totalDegree ≤ D) (e : FourSpacePivot) : (fourSpaceIncidence F H e).bounded (6+(1025+D)) := by
  apply Chart.bounded_meet (pointIncidenceChart_bounded e (Fin.castAdd 9) (Fin.natAdd 20))
  refine ⟨by simp,?_⟩
  intro P hP
  rcases List.mem_append.mp hP with ht | hH
  · obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
    exact (totalDegree_aeval_le (D := 1) F (fun i _ ↦ testCoords_degree e (fun j ↦ ((u j).val:k)) i)).trans
      (by have := hom.totalDegree_le; omega)
  · obtain rfl := List.mem_singleton.mp hH
    exact (totalDegree_rename_le ..).trans (by omega)

/-- Bound the charts of all four-spaces meeting the open. The five
free pivot coordinates of a marked vector can range over a dense open
in every such member, while the incidence has dimension at most 8+1. -/
theorem sevenfold_fourSpaceChartCover (D : ℕ) : ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (F H : Poly k 9), F.IsHomogeneous 3 → F ≠ 0 → H.totalDegree ≤ D → ∀ e : FourSpacePivot,
    (∀ x, eval x F = 0 → eval x H ≠ 0 → dimAtMost (sevenfoldFourSpaceFibre e F x) 1) →
    ∃ Y : Set (Vec k 20), complexity Y b ∧ dimAtMost Y 4 ∧ ∀ w,
      (∀ y ∈ chartSection e w, eval y F = 0) → (∃ x ∈ chartSection e w, eval x H ≠ 0) → w ∈ Y := by
  obtain ⟨b,large⟩ := largeFibreCover 20 9 (29+(6+(1025+D))+1) 4 4
  refine ⟨b,?_⟩
  intro k _ _ _ F H hom nz degree e fibres
  let I := fourSpaceIncidence F H e
  have comp := Chart.complexity_carrier (fourSpaceIncidence_bounded hom degree e)
  have incDim : dimAtMost I.carrier 9 := by
    apply incidence_dimension_over_tail (d := 8) (e := 1) _ ⟨_,comp⟩ _ (hypersurface_dimAtMost nz)
    · intro z hz
      have m := (fourSpaceIncidence_mem hom H e _ _).mp
        (show Fin.append (z ∘ Fin.castAdd 9) (z ∘ Fin.natAdd 20) ∈ I.carrier from Fin.append_castAdd_natAdd.symm ▸ hz)
      exact m.1.2 _ m.1.1
    · intro x
      let S := {w : Vec k 20 | Fin.append w x ∈ I.carrier}
      rcases S.eq_empty_or_nonempty with empty | ⟨w,hw⟩
      · exact Or.inl empty
      obtain ⟨mem,hit⟩ := (fourSpaceIncidence_mem hom H e w x).mp hw
      exact dimAtMost_subset (fun v hv ↦ ((fourSpaceIncidence_mem hom H e v x).mp hv).1)
        (fibres x (mem.2 x mem.1) hit)
  obtain ⟨Y,complex,dim,inY⟩ := large k I.carrier comp incDim
  refine ⟨Y,complex,dim,?_⟩
  intro w van hit
  apply inY
  intro small
  obtain ⟨x,hx,nx⟩ := hit
  let J := chartSectionMap e w
  let Q := linearPullback J H
  obtain ⟨v,rfl⟩ := (chartSectionMap_range e w).ge hx
  have nQ : Q ≠ 0 := fun h ↦ nx ((eval_linearPullback J v H).symm.trans (show eval v Q = 0 by rw [h,map_zero]))
  obtain ⟨P,nP,rel⟩ := coordinate_equation_of_dimension _ small (by decide : 4 < 5) (e ∘ Sum.inl)
  apply mul_ne_zero nP nQ
  apply MvPolynomial.funext
  intro y
  rw [map_mul,map_zero]
  by_cases openAt : eval y Q = 0
  · rw [openAt,mul_zero]
  have mark := (fourSpaceIncidence_mem hom H e w (J y)).mpr ⟨⟨chartVector_mem e w y,van⟩,
    fun zero ↦ openAt ((eval_linearPullback J y H).trans zero)⟩
  have piv : J y ∘ (e ∘ Sum.inl) = y := funext fun i ↦ by simp [J,chartSectionMap,chartVector,Function.comp_def]
  exact mul_eq_zero_of_left (piv ▸ rel _ mark) _

private def normalTriplePolys (e : FourSpacePivot) (a : Fin (3*9)) : Poly k (20+12) :=
  let u : Fin 3 × Fin 9 := finProdFinEquiv.symm a
  let t (j : Fin 4) := X ((finProdFinEquiv (u.1,j)).natAdd 20)
  Sum.elim (fun i : Fin 5 ↦ ∑ j, t j * (-X ((finProdFinEquiv (i,j)).castAdd 12))) t (e.symm u.2)

private theorem normalTriplePolys_degree (e : FourSpacePivot) (a : Fin (3*9)) :
    (normalTriplePolys (k := k) e a).totalDegree ≤ 2 := by
  unfold normalTriplePolys
  dsimp only
  cases e.symm (finProdFinEquiv.symm a).2 with
  | inl i => exact totalDegree_finsetSum_le fun _ _ ↦ (totalDegree_mul ..).trans (by simp)
  | inr j => simp

private theorem triple_mem_chartImage (e : FourSpacePivot) (W : Submodule k (Vec k 9)) (w : Vec k 20)
    (chart : (W : Set _) = chartSection e w) (Y : Set (Vec k 20)) (hw : w ∈ Y) (z : Vec k (3*9))
    (rows : ∀ i, (normalFrameMatrix z).row i ∈ coordinateAnnihilator W) :
    z ∈ parametrizedImage Y (normalTriplePolys e) := by
  let t (a : Fin (3*4)) := let p := finProdFinEquiv.symm a; z (finProdFinEquiv (p.1,e (.inr p.2)))
  have orth := coordinateAnnihilator_chart e w W chart
  have eq (i) : (normalFrameMatrix z).row i ∈ chartSection ((Equiv.sumComm _ _).trans e) (dualChartCoordinates w) :=
    orth ▸ rows i
  refine ⟨w,hw,t,?_⟩
  funext a
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨l,rfl⟩ := e.surjective j
  cases l with
  | inl l => simpa [normalTriplePolys,t,dualChartCoordinates,normalFrameMatrix] using eq i l
  | inr l => simp [normalTriplePolys,t]

theorem sevenfold_frameCover_of_fourSpaceFibres (K : Type) [Field K] [NumberField K]
    (geometry : sevenfoldFourSpacePointGeometry K) : sevenfoldFourParentFrameCover K := by
  classical
  obtain ⟨D,openCut⟩ := geometry
  obtain ⟨b,charts⟩ := sevenfold_fourSpaceChartCover D
  obtain ⟨c,images⟩ := parametrizedImage_complexity 20 12 27 b 2
  let ord := Fintype.equivFin FourSpacePivot
  refine ⟨27 + Fintype.card FourSpacePivot*c,D,?_⟩
  intro F geo norm eff gauss
  obtain ⟨r,H,hr,deg,hom,proper,through⟩ := openCut F geo norm eff gauss
  choose Y comp dim lift using fun e ↦ charts (Alg K) (geometric F) H (geo.1.map _) geo.2.ne_zero
    (hom.totalDegree_le.trans deg) e (fun x hx hit ↦ through x hx hit e)
  let part (i : Fin (Fintype.card FourSpacePivot)) := parametrizedImage (Y (ord.symm i)) (normalTriplePolys (ord.symm i))
  refine ⟨r,H,⋃ i, part i,hr,deg,hom,proper,complexity_iUnion_fin part (fun i ↦
    images (Alg K) _ _ (comp _) (normalTriplePolys_degree _)),dimAtMost_iUnion_fin part (fun i ↦ ?_),?_⟩
  · apply dimAtMost_of_affineDim_le
    have d := affineDim_le_of_dimAtMost (dim (ord.symm i))
    calc
      _ ≤ affineDim (Y (ord.symm i)) + (12 : WithBot ℕ∞) := parametrizedImage_dimension _ _
      _ ≤ (4 : WithBot ℕ∞) + 12 := add_le_add d le_rfl
      _ = _ := rfl
  · intro W rk van hit z rows
    obtain ⟨e,w,eq,_⟩ := subspace_frameChart (r := 5) (s := 4) rfl W rk
    have chart : (W : Set _) = chartSection e w := eq ▸ chartSectionMap_range e w
    have member := lift e w (chart ▸ van) (chart ▸ hit)
    apply Set.mem_iUnion.mpr
    exact ⟨ord e,by simpa only [part,Equiv.symm_apply_apply] using triple_mem_chartImage e W w chart (Y e) member z rows⟩

end DimensionGrowth
