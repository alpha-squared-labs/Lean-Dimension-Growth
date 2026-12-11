/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantFullExtension
public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantCosetTopStratum
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests

/-! Passing from a rational split or Hermitian section to the geometric
matrix hyperplane. The eight dual trace functionals certify geometric
injectivity of the coordinate frame over the algebraic closure. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

omit [Fintype E] in
/-- A matrix representing every original section frequency, independently
of any Fourier estimate or choice of an additive character. -/
theorem determinantSection_dualTrace [NeZero (2:E)] (F : Poly k 8)
    (U : Vec k 8 →ₗ[k] Mat E 3) (N : Mat E 3) (model : matrixPresentation F U N)
    (nz : N≠0) (degree : finrank k E=1 ∨ finrank k E=2) (l : Vec k 8) :
    ∃ A : Mat E 3, (finrank k E=2 → frobeniusAdj (k:=k) A=A) ∧
      ∀ x, algebraMap k E (dot l x)=(A*U x).trace := by
  obtain ⟨G,V,_,full⟩ := determinantSection_fullPresentation F U N model nz degree
  obtain ⟨I,ν,inj,nonzero,over,range,_,_⟩ := determinantPresentations_hyperplane F G U V N model full degree
  obtain ⟨w,lift,_⟩ := hyperplaneFrequency_fibre I inj ν nonzero range l
  obtain ⟨A,real,recover⟩ := matrixPresentation_dualTrace G V full degree w
  refine ⟨A,real,fun x ↦ ?_⟩
  rw [←lift,quotientFourierFrequency_dot,←over x]
  exact recover (I x)

omit [Fintype E] in
theorem determinantFrame_rankMap {L : Type} [Field L] (φ : E →+* L) (M : Mat E 3) :
    (M.map φ).rank=M.rank := by
  apply eq_of_forall_le_iff
  intro r
  have minors (a b : Fin r ↪ Fin 3) : ((M.map φ).submatrix a b).det=φ (M.submatrix a b).det :=
    (φ.map_det _).symm
  rw [flagFrame_rank_iff_minor,flagFrame_rank_iff_minor]
  constructor <;> rintro ⟨a,b,ne⟩ <;> refine ⟨a,b,?_⟩
  · exact fun zero ↦ ne ((minors a b).trans ((congrArg φ zero).trans (map_zero φ)))
  · rw [minors]
    exact (map_ne_zero_iff φ φ.injective).mpr ne

/-- Scalar extension of the section and all of its rational trace
pairings, including the original Hermitian displacement matrices. -/
theorem determinantSection_traceTransport [NeZero (2:E)] (F : Poly k 8)
    (U : Vec k 8 →ₗ[k] Mat E 3) (N : Mat E 3) (model : matrixPresentation F U N)
    (nz : N≠0) (degree : finrank k E=1 ∨ finrank k E=2) :
    ∃ (φ : E →ₐ[k] Alg k) (V : Vec (Alg k) 8 →ₗ[Alg k] Mat (Alg k) 3), Function.Injective V ∧
      (∀ x : Vec k 8, V (extendVec (algebraMap k (Alg k)) x)=(U x).map φ) ∧
      (∀ y, (N.map φ*V y).trace=0) ∧ ∀ (l : Vec k 8) (A : Mat E 3),
        (∀ x, algebraMap k E (dot l x)=(A*U x).trace) →
        ∀ y, (A.map φ*V y).trace=dot (extendVec (algebraMap k (Alg k)) l) y := by
  classical
  let φ : E →ₐ[k] Alg k := IsAlgClosed.lift
  let f := φ.toRingHom
  let e (i : Fin 8) : Vec k 8 := Pi.single i 1
  let V := Fintype.linearCombination (Alg k) (fun i ↦ (U (e i)).map f)
  have comm (t : k) : f (algebraMap k E t)=algebraMap k (Alg k) t := φ.commutes t
  have orth (x : Vec k 8) : (N*U x).trace=0 := by
    have mem : U x∈Set.range U := ⟨x,rfl⟩
    rw [model.2.1] at mem
    exact mem.2
  have paired (A B : Mat E 3) : (A.map f*B.map f).trace=f (A*B).trace := by
    have product : (A*B).map f=A.map f*B.map f := by ext i j; exact f.map_matrix_mul A B i j
    rw [←product,AddMonoidHom.map_trace]
  have pairing (A : Mat E 3) (y : Vec (Alg k) 8) :
      (A.map f*V y).trace=∑ i, y i*f ((A*U (e i)).trace) := by
    rw [show V y=∑ i, y i • (U (e i)).map f from rfl,Matrix.mul_sum,Matrix.trace_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mul_smul,trace_smul,paired]; rfl
  choose A _ dual using fun j : Fin 8 ↦ determinantSection_dualTrace F U N model nz degree (e j)
  have entry (i j : Fin 8) : f ((A j*U (e i)).trace)=if i=j then 1 else 0 := by
    rw [←dual,comm]
    change algebraMap k (Alg k) (e j ⬝ᵥ Pi.single i 1)=_
    rw [dotProduct_single,mul_one]
    simp [e,Pi.single_apply]
  have read (j : Fin 8) (y : Vec (Alg k) 8) : ((A j).map f*V y).trace=y j := by
    rw [pairing]
    simp [entry,mul_ite]
  have base (x : Vec k 8) : V (extendVec (algebraMap k (Alg k)) x)=(U x).map f := by
    have expand : ∑ i, x i • e i=x := by
      funext j
      simp [e,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite]
    have mapped : ∑ i, x i • U (e i)=U x := by simpa only [map_sum,map_smul] using congrArg U expand
    ext a b
    have ent := congrArg (fun Z : Mat E 3 ↦ Z a b) mapped
    change (∑ i, x i • U (e i)) a b=U x a b at ent
    rw [Matrix.sum_apply] at ent
    change ∑ i, x i • (U (e i) a b)=U x a b at ent
    change (∑ i, algebraMap k (Alg k) (x i) • (U (e i)).map f) a b=_
    rw [Matrix.sum_apply]
    change ∑ i, algebraMap k (Alg k) (x i)*f (U (e i) a b)=f (U x a b)
    simpa only [Algebra.smul_def,map_sum,map_mul,comm] using congrArg f ent
  refine ⟨φ,V,fun x y same ↦ funext fun j ↦ (read j x).symm.trans (?_ : _=y j),base,fun y ↦ ?_,
    fun l A trace y ↦ ?_⟩
  · rw [same,read]
  · exact (pairing N y).trans (by simp [orth])
  · have entry (i : Fin 8) : f ((A*U (e i)).trace)=algebraMap k (Alg k) (l i) := by
      rw [←trace,comm]
      change algebraMap k (Alg k) (l ⬝ᵥ Pi.single i 1)=_
      rw [dotProduct_single,mul_one]
    apply (pairing A y).trans
    exact Finset.sum_congr rfl fun i _ ↦ by rw [entry]; exact mul_comm ..

/-- The extended frame retains the exact ranks of the normal and of
all original displacements. -/
theorem determinantSection_geometricFrame [NeZero (2:E)] (F : Poly k 8)
    (U : Vec k 8 →ₗ[k] Mat E 3) (N : Mat E 3) (model : matrixPresentation F U N)
    (nz : N≠0) (degree : finrank k E=1 ∨ finrank k E=2) :
    ∃ (V : Vec (Alg k) 8 →ₗ[Alg k] Mat (Alg k) 3) (B : Mat (Alg k) 3),
      Function.Injective V ∧ B.rank=N.rank ∧ B≠0 ∧ (∀ y, (B*V y).trace=0) ∧
      ∀ x : Vec k 8, (V (extendVec (algebraMap k (Alg k)) x)).rank=(U x).rank := by
  obtain ⟨φ,V,inj,base,orth,_⟩ := determinantSection_traceTransport F U N model nz degree
  let f := φ.toRingHom
  refine ⟨V,N.map f,inj,determinantFrame_rankMap f N,?_,orth,fun x ↦ ?_⟩
  · intro zero
    apply nz
    ext a b
    apply f.injective
    exact (congrFun (congrFun zero a) b).trans (map_zero f).symm
  · rw [base]
    exact determinantFrame_rankMap f (U x)

/-- The complete level-seven contribution to the eight-coordinate
Fourier average. The geometric support has bounded complexity and
codimension twelve in the original displacement-frequency coordinates. -/
theorem determinantCoset_topRow :
    ∃ b, ∀ (k E : Type) [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E] [NeZero (2:E)],
      ∀ (F : Poly k 8) (U : Vec k 8 →ₗ[k] Mat E 3) (N : Mat E 3),
        matrixPresentation F U N → N≠0 → finrank k E=1 ∨ finrank k E=2 →
        ∃ T : Set (Vec (Alg k) (8+8)), complexity T b ∧ codimAtLeast T 12 ∧
          (∀ z : Vec k (8+8), extendVec (algebraMap k (Alg k)) z∈T ↔
            (U (front z)).rank≤1 ∧ back z=(0 : Vec k 8)) ∧
          ∀ (z : Vec k (8+8)) (A : Mat E 3),
            (∀ x, algebraMap k E (dot (back z) x)=(A*U x).trace) →
            ((Finset.univ.filter (fun t : k ↦ detExceptional 7 (U (front z)) (A+t • N))).card : ℝ)*
              residueSize k^7/residueSize k ≤
              if extendVec (algebraMap k (Alg k)) z∈T then residueSize k^6 else 0 := by
  obtain ⟨b,complex⟩ := determinantCoset_rankOneZeroFrequency_complexity
  refine ⟨b,?_⟩
  intro k E _ _ _ _ _ _ F U N model nz degree
  obtain ⟨V,B,inj,_,nonzero,orth,rank⟩ := determinantSection_geometricFrame F U N model nz degree
  let ι := algebraMap k (Alg k)
  let T := {z : Vec (Alg k) (8+8) | (V (front z)).rank≤1 ∧ back z=(0 : Vec (Alg k) 8)}
  have member (z : Vec k (8+8)) : extendVec ι z∈T ↔ (U (front z)).rank≤1 ∧ back z=(0 : Vec k 8) := by
    change (V (extendVec ι (front z))).rank≤1 ∧ extendVec ι (back z)=(0 : Vec (Alg k) 8) ↔ _
    rw [rank]
    apply and_congr_right
    intro _
    constructor
    · intro zero
      funext i
      exact ι.injective ((congrFun zero i).trans (map_zero ι).symm)
    · rintro van
      rw [van]
      exact funext fun _ ↦ map_zero ι
  refine ⟨T,complex _ V,determinantCoset_rankOneZeroFrequency_codim V inj B nonzero orth,member,?_⟩
  intro z A trace
  let S := Finset.univ.filter (fun t : k ↦ detExceptional 7 (U (front z)) (A+t • N))
  have bound := determinantCoset_topLine F U N model nz A (back z) (front z) trace
  let q := residueSize k
  have qpos : (0:ℝ)<q := Nat.cast_pos.mpr Fintype.card_pos
  change (S.card : ℝ)*q^7/q ≤ _
  by_cases hit : S.Nonempty
  · obtain ⟨zero,one⟩ := bound.2 hit
    have on : extendVec (algebraMap k (Alg k)) z∈T := (member z).mpr ⟨one.le,zero⟩
    have card : S.card=1 := Nat.le_antisymm bound.1 (Finset.card_pos.mpr hit)
    simp only [on,ite_true,card,Nat.cast_one,one_mul,show q^7=q^6*q by ring,
      mul_div_cancel_right₀ _ qpos.ne']
    exact le_rfl
  · rw [Finset.not_nonempty_iff_eq_empty.mp hit,Finset.card_empty,Nat.cast_zero,zero_mul,zero_div]
    split_ifs <;> positivity

end DimensionGrowth
