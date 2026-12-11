/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricVertexZeroKernel
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricVertexZeroFreeSum
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricVertexZeroUniqueRows
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioFrequencySubspaceSupport
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricVertexZeroCubeTrace
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioScaleFibreCover
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricVertexZeroFiveScales
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFullRow
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! Nine original variables and a five-dimensional vertex.  The top ratio
weight retains its original scalar in the incidence, so summing over all
scales costs a full power only on a base of dimension at most five. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.QuadricVertexZero

set_option maxHeartbeats 600000 in
theorem nine_rows {H : EtaleData} (ratio : Claim.cubicRatio H) (trace : Claim.traceAndWeights H)
    (betti : Claim.uniformBetti H) :
    ∃ (p₀ b : ℕ) (A : ℝ),0<A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],
      p₀<ringChar k → ∀ (L : Vec k 9 ≃ₗ[k] Vec k 5 × Vec k 4)
      (F : Poly k 9) (M : Mat k 5) (B : Vec k 4 →ₗ[k] Vec k 5) (C : Poly k 4),
      F.IsHomogeneous 3 → M.IsSymm → Function.Surjective (M.mulVecLin.range.mkQ.comp B) → C.IsHomogeneous 3 →
      Squarefree (geometric (linearPullback flagTailLift C)) → effective (linearPullback flagTailLift C)=3 →
      (∀ x t,eval (L.symm (x,t)) F=t 0*quad M x+t 0*dot x (B t)+eval t C) →
      ∀ ψ : AddChar k ℂ,ψ≠1 → fitsFifth (fun z : Vec k (9+9) ↦ piece ψ F (head L) (front (m:=9) (n:=9) z) (back (m:=9) (n:=9) z)) A b := by
  obtain ⟨p,b,A,pos,unique⟩ := unique_rows ratio trace betti 5 (by decide)
  obtain ⟨q,a,C₀,cp,strata⟩ := CubicRatio.fixedScalarTraceStrata H ratio trace betti
  obtain ⟨c,images⟩ := ratioFrequencySubspaceCoordinates 9 3 a 19 id
  obtain ⟨f,K,nn,cover⟩ := ratioScaleFibreCover 18 (19+3*c) 5 (by decide)
  let e := max (18+(18+1)+1) f
  let b' := 18+e+3
  let M₀ := C₀+K*C₀
  have enlarged : C₀≤M₀ := le_add_of_nonneg_right (mul_nonneg nn cp.le)
  refine ⟨max p q,b+b',A+M₀,add_pos pos (cp.trans_le enlarged),?_⟩
  intro k _ _ _ _ large L F M B C hom sym onto ch sq eff model ψ nt
  let T := boundaryFrame L
  let Y := head L
  let P := linearPullback flagTailLift C
  have ph : P.IsHomogeneous 3 := homogeneous_linearPullback _ ch
  have marked a y z : Y (T (a,y,z))=y := congrArg Prod.fst (coordinates L a y z)
  have boundary := boundaryValue L F M B C model
  have first := unique k ((le_max_left ..).trans_lt large) T Y (spatial L) (coordinates L) F P hom ph sq eff boundary ψ nt
  let G (z : Vec k (9+9)) := freePiece ψ F T Y (front (m:=9) (n:=9) z) (back (m:=9) (n:=9) z)
  obtain ⟨S,cx,cod,on⟩ := joint_kernel T (shiftMap L M B) (shiftMap_onto L M B onto)
  have station (z) (live : G z≠0) : shiftMap L M B (front z)=0 ∧ planeBaseZeroFree T (back z)=0 := by
    obtain ⟨hy,grad,freq⟩ := freePiece_station T Y marked F hom P boundary ψ nt (front (m:=9) (n:=9) z) (back (m:=9) (n:=9) z) (by omega) live
    exact ⟨shift_zero_of_free L F hom M sym B C ch model _ hy grad,freq⟩
  let D := (shiftMap L M B).ker
  have kd : finrank k D=4 := by
    have dim := (shiftMap L M B).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (shiftMap_onto L M B onto),finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
    change 5+finrank k D=9 at dim
    omega
  obtain ⟨t,units,classes⟩ := planeBase_threeCubeClasses (k:=k)
  let V (i : Fin 3) := {z | H.weightRank (ratioPhase P (t i)) ψ z 6 6≠0}
  have cell (i : Fin 3) := strata k ((le_max_right ..).trans_lt large) 3 (Or.inr rfl) P (t i) ψ (units i) nt ph sq eff
  have image (i : Fin 3) := images k F Y (spatial L) D (t i) 1 (V i) hom
    (show 1+finrank k D+1≤19 by rw [kd];decide) (cell i).1 (cell i).2.1
  choose W cw dw enter using image
  let T₀ := ⋃ i,W i
  have ct : complexity T₀ (19+3*c) := complexity_iUnion_fin _ cw
  have dt : dimAtMost T₀ (6:ℕ) := by
    apply dimAtMost_iUnion_fin
    intro i
    have cd := dw i
    rw [kd] at cd
    rcases cd with empty | ⟨_,d⟩
    · exact Or.inl empty
    · exact dimAtMost_of_affineDim_le _ d
  obtain ⟨U,cu,du,count⟩ := cover k T₀ ct dt
  have high (z : Vec k (9+9)) : ‖G z‖≤C₀*residueSize k^(7:ℝ) := by
    have bd := freePiece_bound T Y marked F hom P boundary ψ nt (front (m:=9) (n:=9) z) (back (m:=9) (n:=9) z) (by decide) C₀ cp.le 3
    rw [show (7:ℝ)=((5-2:ℕ):ℝ)+3+1 by norm_num]
    apply bd
    intro u live
    have nu : u≠0 := by rintro rfl;exact live (scaleTerm_zero ..)
    have all := (strata k ((le_max_right ..).trans_lt large) 3 (Or.inr rfl) P u ψ nu nt ph sq eff).2.2.2.2
    rw [show (3:ℝ)=((3:ℕ):ℝ) from rfl,Real.rpow_natCast]
    exact (all _).1
  have low (z : Vec k (9+9)) (away : ¬geomGrid U z) : ‖G z‖≤M₀*residueSize k^(13/2:ℝ) := by
    by_cases live : G z≠0
    swap
    · rw [not_ne_iff.mp live,norm_zero]
      exact mul_nonneg (cp.le.trans enlarged) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    let bad : Set k := {u | geomGrid T₀ (Fin.append z (fun _ : Fin 1 ↦ u))}
    have cnt : CardBound bad K := count z away
    dsimp only [G,M₀]
    refine freePiece_fiveScales T Y marked F hom P boundary ψ nt (front (m:=9) (n:=9) z) (back (m:=9) (n:=9) z) C₀ K cp.le nn bad cnt ?_
    intro u au
    obtain ⟨l,s,i,scale,hy,recov,amp⟩ := scaleTerm_cubeWithScalar T Y (spatial L) (coordinates L) F hom P ph boundary ψ nt t classes
      (front (m:=9) (n:=9) z) (back (m:=9) (n:=9) z) u (by decide) au
    dsimp only
    rw [amp]
    have point := (cell i).2.2.2.2 (Fin.snoc l (2*u*eval (front z) F+dot (back z) (front z)))
    refine ⟨point.1,fun off ↦ ?_⟩
    rw [show (5/2:ℝ)=((3:ℕ):ℝ)-1/2 by norm_num]
    apply point.2.1
    intro hit
    have land := enter i (front (m:=9) (n:=9) z) (back (m:=9) (n:=9) z) l _ s (station z live).1 hy hit recov
    rw [show Fin.append (front (n:=9) z) (back (m:=9) z)=z from Fin.append_castAdd_natAdd,←scale] at land
    exact off (Set.mem_iUnion.mpr ⟨i,land⟩)
  have sec : fitsFifth G M₀ b' := by
    refine fitsFifth_twoSupports (13/2,10) (7,13) M₀ (cp.le.trans enlarged) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) S U G (cx.enlarge (le_max_left ..)) cod (cu.enlarge (le_max_right ..)) du ?_ low ?_
    · intro z
      exact (high z).trans (mul_le_mul_of_nonneg_right enlarged (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    · intro z away;by_contra live;exact away ((on z).mpr (station z live))
  have both := fitsFifth_add pos.le (cp.le.trans enlarged) first sec
  apply (congrArg (fun V : Vec k (9+9) → ℂ ↦ fitsFifth V (A+M₀) (b+b')) ?_).mpr both
  funext z
  exact (unique_add_free ψ F T Y (front (m:=9) (n:=9) z) (back (m:=9) (n:=9) z)).symm

end DimensionGrowth.QuadricVertexZero
