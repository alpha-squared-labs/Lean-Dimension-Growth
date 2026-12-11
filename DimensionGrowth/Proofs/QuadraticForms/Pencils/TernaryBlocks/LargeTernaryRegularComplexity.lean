/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularTernaryCentreRanks
import DimensionGrowth.Proofs.Fourier.CubicRatio.DeterminantCharts.RatioDeterminantUniformGraph
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists

/-! Uniform complexity in the original three normals and their three
linear frequencies. All constants are fixed before the residue field,
the cubic coefficients, the displacement, and the scalar pair. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth.RegularTernaryCentre
variable {k : Type} [Field k] {m : ℕ}
local notation "K" => Alg k

theorem phase_ground_definedOver (A : Mat k m) (B : Fin m → Poly k 3) (c : Poly k 3)
    (v : Vec k m) (σ a d : k) :
    let ι := algebraMap k K
    (phase (A.map ι) (fun i ↦ geometric (B i)) (geometric c) (extendVec ι v) (ι σ) (ι a) (ι d)).definedOver := by
  intro ι g l t
  have fixed (x : k) : g (ι x)=ι x := g.commutes x
  have mask : g (t 0)*(g (t 0)-ι a)*(g (t 0)-ι d) = g (t 0*(t 0-ι a)*(t 0-ι d)) := by
    simp only [map_mul,map_sub,fixed]
  constructor
  · change g (t 0)*(g (t 0)-ι a)*(g (t 0)-ι d)≠0 ↔ t 0*(t 0-ι a)*(t 0-ι d)≠0
    rw [mask,map_ne_zero_iff _ g.injective]
  · intro _
    constructor
    · simp only [phase,eval_geometric_conjugate,extendVec,quad,dot,Matrix.mulVec,dotProduct,
        Matrix.map_apply,map_sub,map_add,map_mul,map_div₀,map_sum,fixed]
      rfl
    · exact (map_pow g (t 0) m).symm

/-- The mask has degree three, the numerator degree at most four,
and the Kummer unit degree m. The two function graphs introduce one
coordinate, giving the common budget max(7,m). -/
theorem phase_uniformComplexity (A : Mat K m) (B : Fin m → Poly K 3) (c : Poly K 3)
    (v : Vec K m) (σ a d : K) (ns : σ≠0) (bh : ∀ i,(B i).totalDegree≤2) (ch : c.totalDegree≤3) :
    (phase A B c v σ a d).bounded (max 7 m) := by
  let Z := phase A B c v σ a d
  let t (i : Fin 3) : Poly K 6 := X (i.natAdd 3)
  let l (i : Fin 3) : Poly K 6 := X (i.castAdd 3)
  let J := rename (Fin.natAdd 3 : Fin 3 → Fin 6) (R:=K)
  let Q := C σ*t 0
  let D := t 0*(t 0-C a)*(t 0-C d)
  let h (i : Fin m) := C σ*J (B i)+C (v i)
  let N := (C σ*J c+∑ i,l i*t i)*Q-∑ i,h i*∑ j,C (A i j)*h j
  let b := max 7 m
  have seven : 7≤b := le_max_left ..
  have coord (i : Fin 3) : (t i).totalDegree=1 := totalDegree_X _
  have dl (i : Fin 3) : (l i).totalDegree=1 := totalDegree_X _
  have shift (s : K) : (t 0-C s).totalDegree≤1 := (totalDegree_sub ..).trans (by simp [coord])
  have dd : D.totalDegree≤3 := (totalDegree_mul ..).trans
    ((Nat.add_le_add ((totalDegree_mul ..).trans (Nat.add_le_add (coord _).le (shift a))) (shift d)))
  have dq : Q.totalDegree≤1 := (totalDegree_mul ..).trans (by simp [coord])
  have dh (i) : (h i).totalDegree≤2 := (totalDegree_add ..).trans (max_le
    ((totalDegree_mul ..).trans (by simp only [totalDegree_C,zero_add]; exact (totalDegree_rename_le ..).trans (bh i)))
    (by simp))
  have dN : N.totalDegree≤4 := by
    apply (totalDegree_sub ..).trans (max_le _ _)
    · apply (totalDegree_mul ..).trans (Nat.add_le_add _ dq)
      apply (totalDegree_add ..).trans (max_le _ _)
      · apply (totalDegree_mul ..).trans
        simpa only [totalDegree_C,zero_add] using (totalDegree_rename_le (Fin.natAdd 3) c).trans ch
      · apply totalDegree_finsetSum_le
        intro i _
        exact (totalDegree_mul ..).trans (by simp [dl,coord])
    · apply totalDegree_finsetSum_le
      intro i _
      apply (totalDegree_mul ..).trans (Nat.add_le_add (dh i) (show _≤2 from ?_))
      apply totalDegree_finsetSum_le
      intro j _
      exact (totalDegree_mul ..).trans (by simpa only [totalDegree_C,zero_add] using dh j)
  let W := {x : Vec K 6 | eval x D≠0}
  have dom : joint Z.domain=W := by ext x; simp [joint,Z,phase,W,D,t]
  have den (x : Vec K 6) (hx : eval x D≠0) : eval x Q≠0 := by
    simp only [D,map_mul,mul_ne_zero_iff] at hx
    exact (show eval x Q=σ*eval x (t 0) by simp [Q]) ▸ mul_ne_zero ns hx.1.1
  have pull (x : Vec K 6) (p : Poly K 3) : eval x (J p)=eval (back x) p := eval_rename ..
  have rep (x : Vec K 6) (hx : eval x D≠0) :
      Z.value (front (n:=3) x) (back (m:=3) x)*eval x Q=eval x N := by
    have nz : σ*x ((0:Fin 3).natAdd 3)≠0 := by simpa [Q,t] using den x hx
    simp only [Z,phase,N,Q,h,eval_sub,eval_add,eval_mul,eval_C,eval_sum,pull,t,l,eval_X,
      quad,Matrix.mulVec,dotProduct,dot,front,back,sub_mul,div_mul_cancel₀ _ nz]
  let U : Chart K 6 := ⟨[],[D]⟩
  have eq : W=U.carrier := by ext x; simp [W,U,Chart.carrier]
  have domainBound : complexity W b := by
    rw [eq]
    exact ⟨by omega,[U],by simp; omega,by simp [U,Chart.bounded]; omega,by simp⟩
  obtain ⟨_,_,_,_,rv,ru,unit⟩ := phase_bounded A B c v σ a d ns
  refine ⟨dom ▸ domainBound,?_,?_,rv,ru,unit⟩
  · rw [dom]
    exact RatioLeray.principalFractionGraph_complexity (by omega) (by omega) D Q N _ (dd.trans (by omega))
      (by omega) (dN.trans (by omega)) den rep
  · rw [dom]
    have unitDegree : ((t 0)^m).totalDegree≤b := (totalDegree_pow ..).trans (by simp [coord,b])
    apply RatioLeray.principalFractionGraph_complexity (by omega) (by omega) D 1 ((t 0)^m) _
      (dd.trans (by omega)) (by simp [b]) unitDegree (by simp)
    intro x _
    simp [phase,t]

end DimensionGrowth.RegularTernaryCentre
