/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryCriticalPair
import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPolynomialImageGrid
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame

/-! Pullback of the `Claim.regularTernaryCentre` exceptional set to the two endpoint scalars and
the original displacement and frequency. The only denominator is their sum. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {m : ℕ}

@[expose] def largeTernary_scalarFibre (F : Poly k (m+3)) (E : Set (Vec k ((m+3)+3)))
    (z : Vec k ((m+3)+(m+3))) : Set (Vec k 2) :=
  {a | a 0+a 1≠0 ∧ largeTernary_pairParameters F (front z) (back z) (a 0) (a 1)∈E}

set_option maxHeartbeats 900000 in
/-- The reciprocal of the scalar sum is an auxiliary coordinate on a
degree-two graph. Projecting it away bounds the complexity of the whole
incidence in the original variables. -/
theorem largeTernary_scalarFibre_complexity (m b : ℕ) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] (F : Poly k (m+3)), F.totalDegree≤3 →
      ∀ (E : Set (Vec k ((m+3)+3))), complexity E b → complexity (joint (largeTernary_scalarFibre F E)) D := by
  let n := m+3
  let r := (n+n)+2
  let B := r+1+b+b*7
  let d := r+3
  obtain ⟨D,project⟩ := constructibleCoordinateImage_bound (r+1) r (d+B+d*B) (Fin.castAdd 1)
  refine ⟨D,?_⟩
  intro k _ _ F deg E size
  let h (j : Fin n) := ((j.castAdd n).castAdd 2).castAdd 1
  let w (j : Fin n) := ((j.natAdd n).castAdd 2).castAdd 1
  let a (j : Fin 2) : Poly k (r+1) := X ((j.natAdd (n+n)).castAdd 1)
  let t : Poly k (r+1) := X (Fin.last r)
  let σ := a 0+a 1
  let ρ := a 1*t
  let u := σ*ρ*(1-ρ)
  let y : Poly k (r+1) := X (h ((0:Fin 3).natAdd m))
  let ft (j : Fin n) : Poly k (r+1) := X (w j)+u*rename h (pderiv j F)
  let J := Fin.append (Fin.append (front (n:=3) ft) ![σ,ρ*y,(ρ-1)*y]) (back (m:=m) ft)
  have ds : σ.totalDegree≤1 := (totalDegree_add ..).trans (by simp [a])
  have dr : ρ.totalDegree≤2 := (totalDegree_mul ..).trans (by simp [a,t])
  have du : u.totalDegree≤5 := (totalDegree_mul ..).trans (Nat.add_le_add
    ((totalDegree_mul ..).trans (Nat.add_le_add ds dr)) ((totalDegree_sub ..).trans (max_le (by simp) dr)))
  have dg (j : Fin n) : (pderiv j F).totalDegree≤2 := (totalDegree_pderiv_le ..).trans (by omega)
  have df (j) : (ft j).totalDegree≤7 := (totalDegree_add ..).trans (max_le (by simp)
    ((totalDegree_mul ..).trans (Nat.add_le_add du ((totalDegree_rename_le ..).trans (dg j)))))
  have dj (j) : (J j).totalDegree≤7 := by
    cases j using Fin.addCases with
    | left j =>
      cases j using Fin.addCases with
      | left j => simpa [J,front] using df (j.castAdd 3)
      | right j =>
        simp only [J,Fin.append_left,Fin.append_right]
        fin_cases j
        · exact ds.trans (by decide)
        · exact (totalDegree_mul ..).trans ((Nat.add_le_add dr (totalDegree_X _).le).trans (by decide))
        · exact (totalDegree_mul ..).trans ((Nat.add_le_add ((totalDegree_sub ..).trans (max_le dr (by simp)))
            (totalDegree_X _).le).trans (by decide))
    | right j => simpa [J,back] using df (j.natAdd m)
  let T : Chart k (r+1) := ⟨[σ*t-1],[]⟩
  have dc : (σ*t-1).totalDegree≤2 := (totalDegree_sub ..).trans (max_le
    ((totalDegree_mul ..).trans (Nat.add_le_add ds (totalDegree_X _).le)) (by simp))
  have tc : complexity T.carrier d := ⟨by dsimp [d]; omega,[T],by simp [d],by
    simp [T,Chart.bounded,d]; omega,by simp⟩
  let G := T.carrier ∩ (topTwistChartMap J ⁻¹' E)
  have gc := tc.inter (topTwistChart_preimageComplexity J dj size)
  have test (x : Vec k (r+1)) : x∈T.carrier ↔ eval x σ*eval x t=1 := by simp [T,Chart.carrier,sub_eq_zero]
  have read (x : Vec k (r+1)) (good : x∈T.carrier) :
      topTwistChartMap J x = largeTernary_pairParameters F (fun j ↦ x (h j)) (fun j ↦ x (w j))
        (eval x (a 0)) (eval x (a 1)) := by
    have inv : eval x t=(eval x σ)⁻¹ := eq_inv_of_mul_eq_one_left ((mul_comm ..).trans ((test x).mp good))
    have ratio : eval x ρ=eval x (a 1)/(eval x (a 0)+eval x (a 1)) := by simp [ρ,inv,σ,div_eq_mul_inv]
    let f := (fun j ↦ x (w j)) + (eval x σ*eval x ρ*(1-eval x ρ)) • gradientAt F (fun j ↦ x (h j))
    have val (j) : eval x (ft j)=f j := by
      simp only [ft,f,u,eval_mul,eval_add,eval_X,eval_sub,map_one,Pi.add_apply,Pi.smul_apply,smul_eq_mul,gradientAt]
      rw [eval_rename]
      rfl
    funext j
    cases j using Fin.addCases with
    | left j =>
      cases j using Fin.addCases with
      | left j => simpa [topTwistChartMap,J,largeTernary_pairParameters,front,f,σ,ratio] using val (j.castAdd 3)
      | right j => fin_cases j <;> simp [topTwistChartMap,J,largeTernary_pairParameters,σ,ratio,y,back]
    | right j => simpa [topTwistChartMap,J,largeTernary_pairParameters,back,f,σ,ratio] using val (j.natAdd m)
  have eq : (fun x : Vec k (r+1) ↦ x ∘ Fin.castAdd 1) '' G=joint (largeTernary_scalarFibre F E) := by
    ext x
    constructor
    · rintro ⟨s,⟨hs,mem⟩,rfl⟩
      have nz := left_ne_zero_of_mul_eq_one ((test s).mp hs)
      refine ⟨by simpa [σ,a,front,back,Function.comp_def] using nz,?_⟩
      change topTwistChartMap J s∈E at mem
      rw [read s hs] at mem
      change largeTernary_pairParameters F (fun j ↦ s (h j)) (fun j ↦ s (w j))
        (s ((Fin.natAdd (n+n) (0:Fin 2)).castAdd 1)) (s ((Fin.natAdd (n+n) (1:Fin 2)).castAdd 1))∈E
      simpa only [a,eval_X] using mem
    · rintro ⟨nz,mem⟩
      let α := back (m:=n+n) (n:=2) x
      let s : Vec k (r+1) := Fin.snoc (α:=fun _ ↦ k) x (α 0+α 1)⁻¹
      have left (j : Fin r) : s (j.castAdd 1)=x j := by
        change Fin.snoc (α:=fun _ ↦ k) x _ j.castSucc=x j
        exact Fin.snoc_castSucc ..
      have scalar (i : Fin 2) : eval s (a i)=α i := by simpa only [a,eval_X,α,back] using left (i.natAdd (n+n))
      have hs : s∈T.carrier := (test s).mpr (by
        simp only [σ,map_add,scalar,t,eval_X,s,Fin.snoc_last]
        exact mul_inv_cancel₀ nz)
      refine ⟨s,⟨hs,?_⟩,_root_.funext left⟩
      change topTwistChartMap J s∈E
      rw [read s hs,scalar,scalar]
      simp only [h,w,left]
      exact mem
  rw [←eq]
  exact project k G gc

end DimensionGrowth
