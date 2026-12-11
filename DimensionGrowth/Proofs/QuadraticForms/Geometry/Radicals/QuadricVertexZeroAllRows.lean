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
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFullRow
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! Zero-centre fifth-scale rows in a four-normal frame. The free-scale top weight
is measured on the image of four displacement parameters, a cube scale
and the one-dimensional fixed-class frequency locus. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.QuadricVertexZero

theorem all_rows {H : EtaleData} (ratio : Claim.cubicRatio H) (trace : Claim.traceAndWeights H)
    (betti : Claim.uniformBetti H) (N : ℕ) (wide : 6≤N) :
    let n := N+4
    ∃ (p₀ b : ℕ) (A : ℝ),0<A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],
      p₀<ringChar k → ∀ (L : Vec k n ≃ₗ[k] Vec k N × Vec k 4)
      (F : Poly k n) (M : Mat k N) (B : Vec k 4 →ₗ[k] Vec k N) (C : Poly k 4),
      F.IsHomogeneous 3 → M.IsSymm → Function.Surjective (M.mulVecLin.range.mkQ.comp B) → C.IsHomogeneous 3 →
      Squarefree (geometric (linearPullback flagTailLift C)) → effective (linearPullback flagTailLift C)=3 →
      (∀ x t,eval (L.symm (x,t)) F=t 0*quad M x+t 0*dot x (B t)+eval t C) →
      ∀ ψ : AddChar k ℂ,ψ≠1 → fitsFifth (fun z : Vec k (n+n) ↦ piece ψ F (head L) (front z) (back z)) A b := by
  intro n
  obtain ⟨p,b,A,pos,unique⟩ := unique_rows ratio trace betti N (by omega)
  obtain ⟨q,a,C₀,cp,strata⟩ := CubicRatio.fixedScalarTraceStrata H ratio trace betti
  let d := (n+n)+((n+n)+1)+1
  obtain ⟨c,images⟩ := ratioFrequencySubspaceSupport n 3 a
  let e := max d ((n+n)+3*c)
  let b' := (n+n)+e+3
  refine ⟨max p q,b+b',A+C₀,add_pos pos cp,?_⟩
  intro k _ _ _ _ large L F M B C hom sym onto ch sq eff model ψ nt
  let T := boundaryFrame L
  let Y := head L
  let P := linearPullback flagTailLift C
  have ph : P.IsHomogeneous 3 := homogeneous_linearPullback _ ch
  have marked a y z : Y (T (a,y,z))=y := congrArg Prod.fst (coordinates L a y z)
  have boundary := boundaryValue L F M B C model
  have first := unique k ((le_max_left ..).trans_lt large) T Y (spatial L) (coordinates L) F P hom ph sq eff boundary ψ nt
  let G (z : Vec k (n+n)) := freePiece ψ F T Y (front z) (back z)
  obtain ⟨S,cx,cod,on⟩ := joint_kernel T (shiftMap L M B) (shiftMap_onto L M B onto)
  have station (z) (live : G z≠0) : shiftMap L M B (front z)=0 ∧ planeBaseZeroFree T (back z)=0 := by
    obtain ⟨hy,grad,freq⟩ := freePiece_station T Y marked F hom P boundary ψ nt (front z) (back z) (by omega) live
    exact ⟨shift_zero_of_free L F hom M sym B C ch model _ hy grad,freq⟩
  let D := (shiftMap L M B).ker
  have kd : finrank k D=4 := by
    have dim := (shiftMap L M B).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (shiftMap_onto L M B onto),finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
    change N+finrank k D=N+4 at dim
    omega
  obtain ⟨t,units,classes⟩ := planeBase_threeCubeClasses (k:=k)
  let V (i : Fin 3) := {z | H.weightRank (ratioPhase P (t i)) ψ z 6 6≠0}
  have cell (i : Fin 3) := strata k ((le_max_right ..).trans_lt large) 3 (Or.inr rfl) P (t i) ψ (units i) nt ph sq eff
  have image (i : Fin 3) := images k F Y (spatial L) D (t i) 1 (V i) hom
    (show 1+finrank k D+1≤n+n by rw [kd];dsimp [n];omega) (cell i).1 (cell i).2.1
  choose W cw dw enter using image
  let U := ⋃ i,W i
  have cu : complexity U ((n+n)+3*c) := complexity_iUnion_fin _ cw
  have du : codimAtLeast U (2*N+2) := by
    have num : (n+n)-(1+finrank k D+1)=2*N+2 := by rw [kd];dsimp [n];omega
    have dims (i : Fin 3) : dimAtMost (W i) ((n+n)-(2*N+2):ℕ) := by
      have cod := dw i
      rw [num] at cod
      rcases cod with empty | ⟨_,d⟩
      · exact Or.inl empty
      · exact dimAtMost_of_affineDim_le _ d
    exact Or.inr ⟨by dsimp [n];omega,affineDim_le_of_dimAtMost (dimAtMost_iUnion_fin _ dims)⟩
  have high (z) : ‖G z‖≤C₀*residueSize k^((N:ℝ)+2) := by
    have bd := freePiece_bound T Y marked F hom P boundary ψ nt (front z) (back z) (by omega) C₀ cp.le 3
    have expo : ((N-2:ℕ):ℝ)+3+1=(N:ℝ)+2 := by rw [Nat.cast_sub (by omega : 2≤N)];norm_num;ring
    rw [←expo]
    apply bd
    intro u live
    have nu : u≠0 := by rintro rfl;exact live (scaleTerm_zero ..)
    have all := (strata k ((le_max_right ..).trans_lt large) 3 (Or.inr rfl) P u ψ nu nt ph sq eff).2.2.2.2
    rw [show (3:ℝ)=((3:ℕ):ℝ) from rfl,Real.rpow_natCast]
    exact (all _).1
  have low (z) (away : ¬geomGrid U z) : ‖G z‖≤C₀*residueSize k^((N:ℝ)+3/2) := by
    by_cases live : G z≠0
    swap
    · rw [not_ne_iff.mp live,norm_zero];exact mul_nonneg cp.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have bd := freePiece_bound T Y marked F hom P boundary ψ nt (front z) (back z) (by omega) C₀ cp.le (3-1/2)
    have expo : ((N-2:ℕ):ℝ)+(3-1/2)+1=(N:ℝ)+3/2 := by rw [Nat.cast_sub (by omega : 2≤N)];norm_num;ring
    rw [←expo];apply bd
    intro u au
    obtain ⟨l,s,i,hy,recov,amp⟩ := scaleTerm_cube T Y (spatial L) (coordinates L) F hom P ph boundary ψ nt t classes
      (front z) (back z) u (by omega) au
    rw [amp]
    have off : ¬geomGrid (V i) (Fin.snoc l (2*u*eval (front z) F+dot (back z) (front z))) := by
      intro hit
      have land := enter i (front z) (back z) l _ s (station z live).1 hy hit recov
      rw [show Fin.append (front (n:=n) z) (back (m:=n) z)=z from Fin.append_castAdd_natAdd] at land
      exact away (Set.mem_iUnion.mpr ⟨i,land⟩)
    exact ((cell i).2.2.2.2 _).2.1 off
  have sec : fitsFifth G C₀ b' := by
    refine fitsFifth_twoSupports ((N:ℝ)+3/2,2*N) ((N:ℝ)+2,2*N+2) C₀ cp.le (by simp;omega) (by simp)
      ?_ ?_ ?_ S U G (cx.enlarge (le_max_left ..)) cod (cu.enlarge (le_max_right ..)) du high low ?_
    · dsimp only [n];push_cast;linarith [Nat.cast_nonneg (α:=ℝ) N]
    · dsimp only [n];push_cast;linarith [show (6:ℝ)≤N by exact_mod_cast wide]
    · dsimp only [n];push_cast;linarith [show (6:ℝ)≤N by exact_mod_cast wide]
    · intro z away;by_contra live;exact away ((on z).mpr (station z live))
  have both := fitsFifth_add pos.le cp.le first sec
  apply (congrArg (fun V : Vec k (n+n) → ℂ ↦ fitsFifth V (A+C₀) (b+b')) ?_).mpr both
  funext z
  exact (unique_add_free ψ F T Y (front z) (back z)).symm

end DimensionGrowth.QuadricVertexZero
