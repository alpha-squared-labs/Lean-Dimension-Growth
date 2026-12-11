/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollPointRulings
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannIncidence

/-! Actual nonzero output levels retain at most six ternary points before
the omitted normal direction is restored. This holds in every characteristic
for which the projected scroll frame is given. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SingleLineCubicScroll.Frame
variable {k : Type} [Field k] [IsAlgClosed k] {M : NormalForms k 4 4} (D : Frame M)

omit [IsAlgClosed k] in
private theorem squareRoots (c : k) :
    ∃ S : Finset k,S.card≤2 ∧ ∀ s : k,s^2=c → s∈S := by
  classical
  by_cases has : ∃ a : k,a^2=c
  · obtain ⟨a,eq⟩ := has
    exact ⟨{a,-a},(Finset.card_insert_le ..).trans (by simp),fun s hs ↦ by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans eq.symm) with rfl|rfl <;> simp⟩
  exact ⟨∅,by simp,fun s hs ↦ (has ⟨s,hs⟩).elim⟩

/-- The three effective normal variables have at most six values at any
nonzero level. The original omitted coordinate can range freely. -/
theorem levelPoints (w : Vec k 4) (nw : w≠0) :
    ∃ S : Finset (Vec k 3),S.card≤6 ∧ ∀ t : Vec k 4,M.mapValue t=w → Fin.tail (D.source t)∈S := by
  classical
  obtain ⟨R,price,cover⟩ := D.pointRulings w nw
  have cap : R.card≤3 := price.trans (by split <;> decide)
  let c (p : Point k 2) := if h : ∃ u,D.rulingMap p.rep u=w then h.choose else 0
  have read (p : Point k 2) {u} (hu : D.rulingMap p.rep u=w) : u=c p := by
    have h : ∃ v,D.rulingMap p.rep v=w := ⟨u,hu⟩
    simp only [c,h,↓reduceDIte]
    exact D.rulingMap_injective p.rep p.rep_ne_zero (hu.trans h.choose_spec.symm)
  choose S sizes roots using fun p : Point k 2 ↦ squareRoots (c p 0)
  let vec (p : Point k 2) (s : k) : Vec k 3 := ![s*p.rep 0,s*p.rep 1,c p 1/s]
  let C (p : Point k 2) := (S p).image (vec p)
  refine ⟨R.biUnion C,?_,?_⟩
  · calc
      _ ≤ ∑ p∈R,(C p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p∈R,2 := Finset.sum_le_sum fun p _ ↦ (Finset.card_image_le).trans (sizes p)
      _ ≤ 6 := by simpa using (show R.card*2≤6 by omega)
  intro t ht
  let x := binaryPart (D.source t)
  let z := D.source t 3
  have form : D.output w=(D.q (binaryMomentValue x),D.h (binaryMomentValue x)+z • x) :=
    ht ▸ D.values t
  have nx : x≠0 := by
    intro zero
    apply nw;apply D.output.injective
    rw [map_zero,form,zero,show binaryMomentValue (0 : Vec k 2)=0 by funext i;fin_cases i <;> simp [binaryMomentValue]]
    simp
  let p := Projectivization.mk k x nx
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (p.submodule_eq ▸ (show x∈p.submodule from Submodule.mem_span_singleton_self x))
  have ns : s≠0 := fun h ↦ nx (by rw [←hs,h,zero_smul])
  have out : D.rulingMap p.rep ![s^2,z*s]=w := by
    apply D.output.injective
    rw [D.rulingMap_val,form,←hs,moment_smul,map_smul,map_smul,smul_smul]
  have cp := read p out
  have sq : s^2=c p 0 := congrFun cp 0
  have zp : z*s=c p 1 := congrFun cp 1
  refine Finset.mem_biUnion.mpr ⟨p,cover p ⟨_,out⟩,Finset.mem_image.mpr ⟨s,roots p s sq,?_⟩⟩
  funext i
  fin_cases i
  · exact congrFun hs 0
  · exact congrFun hs 1
  · exact (div_eq_iff ns).mpr zp.symm

include D in
/-- After restoring the omitted source coordinate the dimension is at most
one on every nonzero level, including in finite residue characteristic. -/
theorem nonzeroLevel_dimension (w : Vec k 4) (nw : w≠0) : affineDim (M.fiber w)≤1 := by
  classical
  obtain ⟨S,_,cover⟩ := D.levelPoints w nw
  let T := (LinearMap.funLeft k k (Fin.succ : Fin 3 → Fin 4)).comp D.source.toLinearMap
  have sur : Function.Surjective T := fun v ↦ ⟨D.source.symm (Fin.cons 0 v),by
    change Fin.tail (D.source (D.source.symm _))=v;rw [D.source.apply_symm_apply];rfl⟩
  let e := Fintype.equivFin S
  let X (i : Fin (Fintype.card S)) := {z : Vec k 4 | T z=(e.symm i).val}
  have rank := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
  have dim : finrank k T.ker=1 := by omega
  apply affineDim_le_of_dimAtMost (d:=1)
  apply dimAtMost_subset _ (dimAtMost_iUnion_fin X (fun i ↦ dim ▸ affineLinearFibre_dimension T _))
  intro t ht
  exact Set.mem_iUnion.mpr ⟨e ⟨T t,cover t ht⟩,by simp [X]⟩

end DimensionGrowth.SingleLineCubicScroll.Frame
