/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalStationaryFrequency
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalStationaryScalars
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroFiniteTables
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreStrata
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFullRow
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen

/-! The full zero-centre piece of the count for pencils with moving radicals on the two actual endpoint
masks. At rank four the active common radical excludes stationary shifts.
At rank at least five the free-scale top row uses the unused normal frequency. -/
public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open RegularRadical Pencil.ZeroCentre
variable {k : Type} [Field k] {N : ℕ}

private theorem activeGradient [NeZero (2:k)] [NeZero (3:k)] (P : Pencil k N) (F : Poly k (N+2))
    (hom : F.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (h : Vec k (N+2)) (a : Vec k N) (ha : a∈P.commonRadical)
    (live : eval (back h) (radicalOutput P a)≠0) : front (m:=N) (n:=2) (gradientAt F h)≠0 := by
  let p := back (m:=N) (n:=2) h
  have ker : (P.matrix p) *ᵥ a=0 := (show P.commonRadical≤(P.matrix p).mulVecLin.ker from iInf_le _ p) ha
  have sym : (P.matrix p).IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  have kill (d : Vec k N) : ((P.matrix p) *ᵥ d) ⬝ᵥ a=0 := by
    rw [dotProduct_comm,sym.dotProduct_mulVec_comm,ker,dotProduct_zero]
  intro stat
  have van := congrArg (· ⬝ᵥ a) ((tangentGradient P hom model h).symm.trans stat)
  apply live
  rw [output_eval]
  change (fun i ↦ eval p (P.b i)) ⬝ᵥ a=0
  simpa only [add_dotProduct,smul_dotProduct,smul_eq_mul,kill,mul_zero,zero_add,zero_dotProduct,p] using van

/-- At every width and every permitted refinement of the binary principal
chart, the normalized zero-centre contribution fits the fifth-scale table. -/
theorem zeroCentre_fitsFifth (N : ℕ) (seven : 7≤N) : ∃ B : ℕ,∀ (k : Type) [Field k] [Fintype k]
    [NeZero (2:k)] [NeZero (3:k)], 3≤Fintype.card k → ∀ (P : Pencil k N) (F : Poly k (N+2)), F.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (r : ℕ) (I : Fin r ↪ Fin N) (M : Vec k 2 → Prop), (∀ (c : k),c≠0 → ∀ t,M (c • t) ↔ M t) →
    (∀ t,M t → ((P.matrix t).submatrix I I).det≠0) →
    (r<5 → ∃ a∈P.commonRadical,∀ t,M t → eval t (radicalOutput P a)≠0) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=N+2) (fun z ↦ zeroOn ψ F M (front z) (back z)) 5 B := by
  obtain ⟨b,unique⟩ := nonstationaryZero_fitsFifth N seven
  obtain ⟨a,supports⟩ := stationaryFrequencySupports N
  let c := (N+2)+(N+2)+a+3
  refine ⟨b+c,?_⟩
  intro k _ _ _ _ card P F hom model r I M radial chart active ψ nt
  let D (z : Vec k ((N+2)+(N+2))) := front (m:=N) (n:=2) (gradientAt F (front z))
  let G (z : Vec k ((N+2)+(N+2))) := zeroOn ψ F M (front z) (back z)
  have first := unique k F hom P model M radial ψ nt
  let T (z : Vec k ((N+2)+(N+2))) := if D z=0 then G z else 0
  have finish (second : fitsFifth T 3 c) : fitsFifth G 5 (b+c) := by
    have sum := fitsFifth_add (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)≤3) first second
    convert sum using 1
    · funext z; by_cases hz : D z=0 <;> simp only [G,T,show front (m:=N) (n:=2) (gradientAt F (front z))=D z from rfl,hz,ite_true,ite_false,zero_add,add_zero]
    · norm_num
  have formula (z : Vec k ((N+2)+(N+2))) := zeroPieceOn_formula (by omega : 2≤N) ψ nt hom P model M radial (front z) (back z)
  by_cases low : r<5
  · obtain ⟨v,hv,live⟩ := active low
    have zero (z) : T z=0 := by
      by_cases on : M (back (m:=N) (n:=2) (front z))
      · exact ite_eq_right (activeGradient P F hom model (front z) v hv (live _ on))
      · have val : G z=0 := (formula z).trans (ite_eq_right on)
        simp [T,val]
    apply ((first.monoConstant (by norm_num : (2:ℝ)≤5)).enlarge (Nat.le_add_right b c)).of_norm_le
    intro z
    change ‖G z‖≤‖if D z=0 then 0 else G z‖
    by_cases stat : D z=0
    · have vanish : G z=0 := (ite_eq_left stat : T z=G z).symm.trans (zero z)
      simp [stat,vanish]
    · simp [stat]
  obtain ⟨V,S,cv,dv,cs,ds,hit⟩ := supports k card P F hom model r (by omega) I
  let n := N+2
  let q := residueSize k
  have qp : 0≤q := Nat.cast_nonneg _
  have calcRows (z : Vec k (n+n)) :
      (¬geomGrid V z → T z=0) ∧ ‖T z‖≤3*q^N ∧ (¬geomGrid S z → ‖T z‖≤3*q^(N-1)) := by
    let h := front (m:=n) (n:=n) z
    let w := back (m:=n) (n:=n) z
    have hw : Fin.append h w=z := Fin.append_castAdd_natAdd
    have vanish (hz : T z=0) : _ := And.intro (fun (_ : ¬geomGrid V z) ↦ hz) (And.intro
      (show ‖T z‖≤3*q^N by rw [hz,norm_zero]; positivity) (fun (_ : ¬geomGrid S z) ↦
      (show ‖T z‖≤3*q^(N-1) by rw [hz,norm_zero];positivity)))
    by_cases stat : D z=0
    swap
    · exact vanish (ite_eq_right stat)
    by_cases on : M (back (m:=N) (n:=2) h)
    swap
    · exact vanish ((ite_eq_left stat).trans ((formula z).trans (ite_eq_right on)))
    let A := univ.filter (fun u : k ↦ u≠0)
    let t := ∑ u∈A,scaleTerm ψ F h w u
    have eq : T z=(Fintype.card k:ℂ)^(N-2)*t := (ite_eq_left stat).trans ((formula z).trans (ite_eq_left on))
    obtain ⟨off,cap,ordinary⟩ := stationaryScaleSum ψ nt F h w stat
    by_cases v0 : front (m:=N) (n:=2) w=0
    swap
    · exact vanish (eq.trans (mul_eq_zero_of_right _ (off v0)))
    obtain ⟨inV,inS⟩ := hit h w v0
    rw [hw] at inV inS
    have norm : ‖T z‖=q^(N-2)*‖t‖ := by rw [eq,norm_mul,norm_pow,Complex.norm_natCast];rfl
    refine ⟨fun no ↦ (no inV).elim,?_,?_⟩
    · rw [norm]
      calc _ ≤ q^(N-2)*q^2 := mul_le_mul_of_nonneg_left cap (pow_nonneg qp _)
           _ = q^N := by rw [←pow_add,show N-2+2=N by omega]
           _ ≤ 3*q^N := by linarith [pow_nonneg qp N]
    intro no
    have small := ordinary (fun flat ↦ no (inS (chart _ on) stat flat))
    rw [norm]
    calc _ ≤ q^(N-2)*(3*q) := mul_le_mul_of_nonneg_left small (pow_nonneg qp _)
         _ = 3*q^(N-1) := by rw [show N-1=N-2+1 by omega,pow_succ]; ring
  apply finish
  have width : (7:ℝ)≤N := by exact_mod_cast seven
  have rank : (5:ℝ)≤r := by exact_mod_cast (show 5≤r by omega)
  apply fitsFifth_twoSupports (n:=N+2) ((N-1:ℕ),N) (N,N+r+1) 3 (by norm_num) (by simp;omega) (by simp)
    (by push_cast;linarith) (by simp [Nat.cast_sub (by omega : 1≤N)];linarith) (by push_cast;linarith)
    V S T cv dv cs ds
  · intro z;simpa only [Real.rpow_natCast] using (calcRows z).2.1
  · intro z hz;simpa only [Real.rpow_natCast] using (calcRows z).2.2 hz
  · exact fun z ↦ (calcRows z).1

end DimensionGrowth.MovingRadical
