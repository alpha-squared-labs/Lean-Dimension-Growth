/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.QuadricSystems.SingleLineQuadricOrdinaryFourier
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryEndpointModels
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreCentrePencil
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryOutputLine
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.NonzeroCentreLevels
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SevenOutputs.SevenOutputNonzeroCentreComplexity
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! On the quadric image with nonzero level dimension at most one, the
independent ordinary ruling is the only three-dimensional endpoint fibre
over fewer than three base conditions. The zero-output displacement has
two independent normal equations and one independent output equation. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineOrdinaryRuling.SquareProjection
variable {k : Type} [Field k] [IsAlgClosed k] {M : NormalForms k 4 4} (B : SquareProjection M)

private def determinant (v : Vec k 3) : k := v 0*v 2-(v 1)^2
def coneEquation : Poly k 4 := linearPullback B.R (X 0*X 2-X 1^2)

omit [IsAlgClosed k] in
private theorem cone_eval (v : Vec k 4) : eval v B.coneEquation=determinant (B.R v) := by simp [coneEquation,determinant,eval_linearPullback]

omit [IsAlgClosed k] in
private theorem cone_zero (p : Vec k 4) : eval (M.mapValue p) B.coneEquation=0 := by
  rw [B.cone_eval,B.read]
  simp [determinant,binarySquare];ring

omit [IsAlgClosed k] in
private theorem cone_nonzero : B.coneEquation≠0 := by
  obtain ⟨v,eq⟩ := B.ontoR ![1,0,1]
  intro z
  have ev := B.cone_eval v
  simp [z,eq,determinant] at ev

omit [IsAlgClosed k] in
private theorem conic_line {v : Vec k 3} {p : Vec k 2} (np : p≠0)
    (first : determinant v=0) (second : determinant (v+binarySquare p)=0) :
    ∃ a : k,v=a • binarySquare p := by
  obtain ⟨a,u,h⟩ : ∃ (a : k) (u : Vec k 2),v=a • binarySquare u := by
    by_cases n : v 0=0
    · have z : v 1=0 := by simpa [determinant,n] using first
      exact ⟨v 2,![0,1],funext fun i ↦ by fin_cases i <;> simp [binarySquare,n,z]⟩
    · refine ⟨(v 0)⁻¹,![v 0,v 1],funext fun i ↦ ?_⟩
      dsimp [determinant] at first
      fin_cases i <;> simp [binarySquare] <;> field_simp [n];linear_combination first
  have wed : a*(p 0*u 1-p 1*u 0)^2=0 := by
    rw [h] at second
    dsimp [determinant,binarySquare] at second
    linear_combination second
  rcases mul_eq_zero.mp wed with z|sq
  · exact ⟨0,by simpa [z] using h⟩
  obtain ⟨s,eq⟩ := binary_multiple np ((pow_eq_zero_iff (by decide : 2≠0)).mp sq)
  refine ⟨a*s^2,?_⟩
  rw [h,eq];funext i
  fin_cases i <;> simp [binarySquare] <;> ring

/-- An actual three-dimensional endpoint fibre forces the entire
output pencil into the cone, including the zero-centre alternative. -/
theorem threeDimensional_pencil (levels : ∀ y≠0,affineDim (M.fiber y)≤1) (p v : Vec k 4)
    (large : 3≤affineDim (twoEndpointFiber M p v)) (s a : k) :
    eval (s • v+a • M.mapValue p) B.coneEquation=0 := by
  rcases (zeroCentreEndpointFiber M p v).eq_empty_or_nonempty with empty|⟨z,hz⟩
  · rw [twoEndpointFiber_splitCentre,empty,Set.union_empty] at large
    have van (y) (hy : y∈exceptionalOutputCone M) : eval y B.coneEquation=0 := by
      apply hy B.coneEquation
      rintro w (rfl|⟨⟨x,hx⟩,_⟩)
      · change eval (0 : Vec k 4) B.coneEquation=0
        rw [B.cone_eval,map_zero];simp [determinant]
      · exact (show M.mapValue x=w from hx) ▸ B.cone_zero x
    obtain ⟨b,r,sum,prod⟩ := prescribedCentreScalars s a
    have centre : centreOutput v (M.mapValue p) ![b,r]=s • v+a • M.mapValue p := by
      simp only [centreOutput,Matrix.cons_val_zero,Matrix.cons_val_one,neg_add_rev,←neg_smul,sum,prod,add_comm]
    let G := aeval (centreOutputPolys v (M.mapValue p)) B.coneEquation
    have zero : G=0 := by
      by_contra nz
      exact (by decide : ¬(3:WithBot ℕ∞)≤2) (large.trans (affineDim_le_of_dimAtMost (d:=2)
        (centre_small_of_separator M levels p v B.coneEquation van nz)))
    have value : eval ![b,r] G=eval (centreOutput v (M.mapValue p) ![b,r]) B.coneEquation := by
      change aeval (R:=k) ![b,r] (aeval _ B.coneEquation)=_
      rw [comp_aeval_apply,aeval_eq_eval]
      exact congrArg (fun x : Vec k 4 ↦ eval x B.coneEquation) (funext fun i ↦ centreOutput_eval _ _ i _)
    rw [←centre,←value,zero,map_zero]
  · rw [zeroCentre_proportional M p v hz,smul_smul,←add_smul,B.cone_eval,map_smul,B.read]
    simp [determinant,binarySquare];ring

private theorem ordinary_or_proportional (levels : ∀ y≠0,affineDim (M.fiber y)≤1) (z : Vec k 8)
    (nz : M.mapValue (front (n:=4) z)≠0) (large : 3≤affineDim (twoEndpointFiber M (front (n:=4) z) (back (m:=4) z))) :
    z∈B.ordinaryBase ∨ ∃ a : k,back (m:=4) z=a • M.mapValue (front (n:=4) z) := by
  let p : Vec k 4 := front (n:=4) z
  let v : Vec k 4 := back (m:=4) z
  by_cases prop : v∈k ∙ M.mapValue p
  · obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp prop
    exact Or.inr ⟨a,eq.symm⟩
  have np : B.P p≠0 := fun hp ↦ nz (B.base p hp)
  have a := B.threeDimensional_pencil levels p v large 1 0
  have b := B.threeDimensional_pencil levels p v large 1 1
  simp only [one_smul,zero_smul,add_zero,B.cone_eval,map_add,B.read] at a b
  obtain ⟨l,eq⟩ := conic_line np a b
  exact Or.inl ⟨⟨l,by rw [B.read];exact eq⟩,prop⟩

include B in
private theorem zeroBase_codim (levels : ∀ y≠0,affineDim (M.fiber y)≤1) :
    codimAtLeast {z : Vec k 8 | M.mapValue (front (n:=4) z)=0 ∧ 3≤affineDim (twoEndpointFiber M (front (n:=4) z) (back (m:=4) z))} 3 := by
  let A (i : Fin 2) : Poly k 4 := linearPullback B.P (X i)
  let U : DimensionGrowth.Chart k 4 := ⟨List.ofFn A,[]⟩
  let V : DimensionGrowth.Chart k 4 := ⟨[B.coneEquation],[]⟩
  have ker (x : Vec k 4) : x∈U.carrier ↔ x∈B.P.ker := by
    change (_ ∧ _) ↔ B.P x=0
    simp only [U,List.forall_mem_ofFn_iff,A,eval_linearPullback,eval_X,List.not_mem_nil,false_implies,implies_true,and_true,funext_iff,Pi.zero_apply]
  have rank := B.P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr B.ontoP,finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
  have small : dimAtMost U.carrier 2 := dimAtMost_subset (fun x hx ↦ (ker x).mp hx)
    (dimAtMost_of_affineDim_le (B.P.ker : Set (Vec k 4)) (by rw [subspace_affineDim,show finrank k B.P.ker=2 by omega]))
  have cut : dimAtMost V.carrier 3 := dimAtMost_subset (fun x hx ↦ hx.1 B.coneEquation (by simp [V])) (hypersurface_dimAtMost B.cone_nonzero)
  refine Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=5) (dimAtMost_subset ?_ (U.product_dimension V small cut))⟩
  intro z hz
  apply (U.product_mem V z).mpr
  change front (n:=4) z∈U.carrier ∧ back (m:=4) z∈V.carrier
  refine ⟨(ker _).mpr (binarySquare_eq_zero.mp (by rw [←B.read,hz.1,map_zero])),?_⟩
  have cone := B.threeDimensional_pencil levels (front (n:=4) z) (back (m:=4) z) hz.2 1 0
  simpa [V,DimensionGrowth.Chart.carrier] using cone

include B in
/-- The complete nonopposite geometric profile, on every displacement
and every frequency, follows from the original single-line and square
conditions whenever all nonzero output fibres have dimension at most one. -/
theorem endpointGeometry [NeZero (2:k)] (three : (3:k)≠0) (line : singleLine M.base)
    (levels : ∀ y≠0,affineDim (M.fiber y)≤1) : SegreEndpointGeometry M := by
  let Z := {z : Vec k 8 | M.mapValue (front (n:=4) z)=0 ∧ 3≤affineDim (twoEndpointFiber M (front (n:=4) z) (back (m:=4) z))}
  let P := {z : Vec k 8 | ∃ a : k,back (m:=4) z=a • M.mapValue (front (n:=4) z)}
  have bound := B.zeroBase_codim levels
  have dim (p v) := (quaternaryEndpoints_singleLine M line levels p v).1
  have no (p v) : ¬4≤affineDim (twoEndpointFiber M p v) := fun h ↦
    (by decide : ¬(4:WithBot ℕ∞)≤3) (h.trans (affineDim_le_of_dimAtMost (d:=3) (dim p v)))
  obtain ⟨_,size⟩ := ordinaryBase_size
  have cost := codimAtLeast_union (size k M B).2 (codimAtLeast_union (codim_subset (U:=Z) Set.Subset.rfl bound (by decide : 2≤3))
    (codim_subset (U:=P) Set.Subset.rfl (trilinear_proportional_codim M) (by decide : 2≤3)))
  refine ⟨fun p v ↦ dimAtMost_of_affineDim_le _ ((affineDim_le_of_dimAtMost (d:=3) (dim p v)).trans (by decide : (3:WithBot ℕ∞)≤4)),codim_subset ?_ cost le_rfl,bound,?_,?_,?_⟩
  · intro z hz
    by_cases zero : M.mapValue (front (n:=4) z)=0
    · exact Or.inr (Or.inl ⟨zero,hz⟩)
    rcases B.ordinary_or_proportional levels z zero hz with yes|yes
    · exact Or.inl yes
    · exact Or.inr (Or.inr yes)
  · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ no _ _ hz)
  · intro p v np independent large C top
    let z := Fin.append p v
    have fp : front (n:=4) z=p := funext (Fin.append_left p v)
    have bv : back (m:=4) z=v := funext (Fin.append_right p v)
    have ordinary : z∈B.ordinaryBase := (B.ordinary_or_proportional levels z (fp ▸ np) (fp ▸ bv ▸ large)).resolve_right (fp ▸ bv ▸ independent)
    rw [←fp,←bv] at top
    rw [←fp]
    exact (B.ordinaryGeometry three z ordinary _ Set.Subset.rfl).2 C top
  · intro p v high
    exact (no p v high).elim

end DimensionGrowth.SingleLineOrdinaryRuling.SquareProjection
