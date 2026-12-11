/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineOffAxisCubeCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineDoubleRootCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineSquarefreeCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineAxisCubeCount
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineMiddle
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightRayFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FixedFamilies.FixedFamilyInduction
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSpanQuotient
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface

/-! The five possible binary restrictions exhaust the smaller-image branch
of `Claim.fiveOutputsOneLine`. Its nine-coordinate presentation persists through short-vertex
induction with the height measured in the original coordinates. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth
open FiveSingleLine

private theorem radical_ground_shortFree (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n) :
    ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦ singularCodim F 3 ∧ fiveSingleLineRadicalModel F ∧ shortFree F (M*B)) := by
  obtain ⟨Z,hZ,zero⟩ := zeroRestriction_ground_shortFree K n hn
  obtain ⟨T,_,squarefree⟩ := squarefreeRestriction_shortFree K n hn
  obtain ⟨D,_,double⟩ := doubleRoot_shortFree K n hn
  obtain ⟨A,_,axis⟩ := axisCubeRestriction_shortFree K n hn
  obtain ⟨C,_,offAxis⟩ := offAxisCubeRestriction_shortFree K n hn
  let M := max Z (max T (max D (max A C)))
  have zM : Z≤M := le_max_left ..
  have tM : T≤M := (le_max_left ..).trans (le_max_right ..)
  have dM : D≤M := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have aM : A≤M := (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
  have cM : C≤M := (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
  refine ⟨M,hZ.trans zM,fun ε ep ↦ ?_⟩
  obtain ⟨c,pos,count⟩ := (zero.union (squarefree.union (double.union (axis.union offAxis)))) ε ep
  refine ⟨c,pos,?_⟩
  rintro F geo B two ⟨cod,⟨G,cubic,smooth,pres⟩,free⟩
  have shrink {m : ℝ} (hm : m≤M) : shortFree F (m*B) := fun v hv ↦ free v
    ⟨hv.1,hv.2.1,fun i w ↦ (hv.2.2 i w).trans (mul_le_mul_of_nonneg_right hm (by linarith))⟩
  apply count F geo B two
  by_cases van : binaryRestriction G=0
  · exact Or.inl ⟨⟨G,cubic,smooth,van,pres⟩,shrink zM⟩
  right
  by_cases sf : Squarefree (geometric (binaryRestriction G))
  · exact Or.inl ⟨⟨G,cubic,smooth,sf,pres⟩,shrink tM⟩
  right
  by_cases cube : binaryCubeRestriction G
  · obtain ⟨c,l,nc,nl,pure⟩ := cube
    rcases linearCube_cases nc nl pure with on | off
    · exact Or.inr (Or.inl ⟨⟨G,cubic,smooth,on,pres⟩,shrink aM⟩)
    · exact Or.inr (Or.inr ⟨cod,⟨G,cubic,smooth,off,pres⟩,shrink cM⟩)
  exact Or.inl ⟨cod,⟨G,cubic,smooth,van,sf,cube,pres⟩,shrink dM⟩

/-- Every original short-free box in the smaller-image model of `Claim.fiveOutputsOneLine` is
counted uniformly in the equation, including all coefficient heights. -/
theorem fiveSingleLineRadical_shortFree (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n) :
    ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦ singularCodim F 3 ∧ fiveSingleLineRadicalModel (geometric F) ∧ shortFree F (M*B)) := by
  obtain ⟨M,one,count⟩ := radical_ground_shortFree K n hn
  refine ⟨M,one,count.monoFamily ?_⟩
  rintro F _ geo ⟨cod,model,free⟩
  exact ⟨cod,radicalModel_descend F geo.1 cod model,free⟩

/-- The ground-field normal form and singular codimension pass to one
nine-coordinate quotient. A presentation of such a quotient composes
back to a presentation of the original polynomial. -/
private theorem radical_ninePresentation {K : Type} [Field K] [CharZero K] {n : ℕ}
    {F : Poly K n} (geo : geoForm 3 F) :
    (singularCodim F 3 ∧ fiveSingleLineRadicalModel F) ↔ ∃ Q : Poly K 9,
      (singularCodim Q 3 ∧ fiveSingleLineRadicalModel Q) ∧ presents F (fun x ↦ eval x Q) := by
  constructor
  · rintro ⟨cod,G,cubic,smooth,L,sur,form⟩
    obtain ⟨R,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
    let E := MovingEightRayFrame.split (k:=K) 5 4
    let Q := linearPullback (R.comp E.toLinearMap) F
    have on (x) : L (R (E x))=E x := DFunLike.congr_fun right _
    have formQ (x) : eval x Q=dot (E x).1 (ternarySquareCentreMap (Fin.tail (E x).2))+eval (E x).2 G := by
      rw [show eval x Q=eval (R (E x)) F from eval_linearPullback _ x F,form,on]
    let P := E.symm.toLinearMap.comp L
    have onto : Function.Surjective P := E.symm.surjective.comp sur
    have values (v) : eval v F=eval (P v) Q := by rw [form,formQ];simp [P]
    exact ⟨Q,⟨((surjectiveQuotient_singularGeometry P onto geo values).1 3).mp cod,
      G,cubic,smooth,E.toLinearMap,E.surjective,formQ⟩,P,onto,values⟩
  · rintro ⟨Q,⟨cod,G,cubic,smooth,A,onto,form⟩,L,sur,values⟩
    exact ⟨((surjectiveQuotient_singularGeometry L sur geo values).1 3).mpr cod,
      G,cubic,smooth,A.comp L,onto.comp sur,fun x ↦ (values x).trans (form _)⟩

/-- The smaller-image radical-axis model in `Claim.fiveOutputsOneLine` satisfies dimension
growth at all original heights and for arbitrary vertex dimension. -/
theorem fiveSingleLineRadical_allHeights_of_seven (seven : Claim.cubicSevenfolds)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    withEpsilon K n (fun F _ ↦ singularCodim F 3 ∧ fiveSingleLineRadicalModel (geometric F)) := by
  let P (Q : Poly K 9) := singularCodim Q 3 ∧ fiveSingleLineRadicalModel Q
  let family (s : ℕ) (F : Poly K s) := ∃ Q : Poly K 9,P Q ∧ presents F (fun x ↦ eval x Q)
  by_cases large : 9≤n
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le large
    have base : withEpsilon K 9 (fun _ _ ↦ True) := fun ε ep ↦ cubicEstimate_of_variety (d:=7) (seven K 8 ε ep)
    have step (s) (hs : 10≤s) : ∃ M>(0:ℝ),withEpsilon K s (fun F B ↦ family s F ∧ shortFree F (M*B)) := by
      obtain ⟨M,one,count⟩ := radical_ground_shortFree K s hs
      refine ⟨M,zero_lt_one.trans_le one,count.monoFamily ?_⟩
      rintro F _ geo ⟨present,free⟩
      obtain ⟨cod,model⟩ := (radical_ninePresentation geo).mpr present
      exact ⟨cod,model,free⟩
    have all := fixedFamilyInduction K 9 0 P (by decide) (base.monoFamily fun _ _ _ _ ↦ trivial)
      (fun j _ ↦ step _ (by omega)) a (Nat.zero_le _)
    exact all.monoFamily fun F _ geo h ↦ (radical_ninePresentation geo).mp
      ⟨h.1,radicalModel_descend F geo.1 h.1 h.2⟩
  intro ε _
  refine ⟨1,one_pos,?_⟩
  rintro F geo B two ⟨cod,model⟩
  have rank := fiveSingleLineRadicalModel_effective (radicalModel_descend F geo.1 cod model)
  have cap := effective_le_variables F
  omega

end DimensionGrowth
