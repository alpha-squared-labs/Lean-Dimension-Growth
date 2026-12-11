/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarSmoothSectionSums
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarExceptionalFrequencies
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarTangentDirectionCut
import all DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianPullback

/-! Exceptional frequencies of an isolated projective (2,3) slice in the polar pencil estimates in
singular codimension four. It suffices to avoid a point where *both* gradients vanish. Every
parameter in the affine pencil is tested geometrically. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

/-- Points where both equations and all first derivatives vanish. -/
def fourPolarCommonCritical {k : Type} [Field k] {n : ℕ} (Q F : Poly k n) : Set (Vec k n) :=
  singularCone Q ∩ singularCone F

theorem fourPolar_isolatedHyperplaneDimension {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}
    (width : 5≤n) {Q F : Poly k n} (quad : Q.IsHomogeneous 2) (cubic : F.IsHomogeneous 3)
    (sing : dimAtMost (singularCI ![Q,F]) 1) (v : Vec k n) (nv : v≠0) :
    affineDim (homogeneousSection Q F (linForm v))=↑(n-3) := by
  have contact := polarSection_arbitraryContact_dimension quad cubic v nv (d:=1) sing
  have zero : ∀ i,eval 0 (![Q,F,linForm v] i)=0 := by
    intro i;fin_cases i
    · change eval 0 Q=0;rw [eval_zero];exact quad.coeff_eq_zero (by simp)
    · change eval 0 F=0;rw [eval_zero];exact cubic.coeff_eq_zero (by simp)
    · simp [linForm]
  have bound : dimAtMost (singularCI ![Q,F,linForm v]) (n-3:ℕ) := dimAtMost_of_affineDim_le _
    ((affineDim_le_of_dimAtMost contact).trans (by exact_mod_cast (show 1+1≤n-3 by omega)))
  simpa [Fin.forall_fin_succ,homogeneousSection] using
    (equationSystemDimension_of_singular (by omega : 3≤n) ![Q,F,linForm v] zero bound)

private theorem quadricPolar_evaluation {k : Type} [Field k] {n : ℕ} {Q : Poly k n}
    (quad : Q.IsHomogeneous 2) (x z : Vec k n) : eval x (polar Q z)=eval x (linForm (gradientAt Q z)) := by
  obtain ⟨sm,rows,_⟩ := quadricHessian_spec quad
  let A := quadricHessian k n Q
  have grad (y) : gradientAt Q y=A *ᵥ y := funext fun i ↦ by simp [gradientAt,rows,linForm,A,Matrix.mulVec,dotProduct]
  rw [eval_polar_eq_dot_gradient,grad,grad]
  change z ⬝ᵥ A *ᵥ x=_
  rw [sm.dotProduct_mulVec_comm]
  simp [linForm,dotProduct,mul_comm,A]

/-- A nonzero gradient at each singular point suffices for the fixed
tangent cut. If the quadratic gradient vanishes, the next derivative
of the cubic polar detects the complementary hyperplane. -/
theorem fourPolar_isolatedFrequencyJump {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]
    {n : ℕ} (width : 5≤n) {Q F : Poly k n} (quad : Q.IsHomogeneous 2) (cubic : F.IsHomogeneous 3)
    (dim : dimAtMost {x | eval x Q=0 ∧ eval x F=0} (n-2:ℕ))
    (sing : dimAtMost (singularCI ![Q,F]) 1) (node : fourPolarCommonCritical Q F⊆{0}) :
    codimAtLeast (polarFrequencyJump Q F 1) 3 := by
  apply polarFrequency_codimThree_of_fixedTangent quad cubic (by omega) dim sing
  intro z on nz
  have cut (w : Vec k n) (nw : w≠0) := (fourPolar_isolatedHyperplaneDimension width quad cubic sing w nw).le
  by_cases qr : gradientAt Q z≠0
  · apply dimAtMost_subset (T:=homogeneousSection Q F (linForm (gradientAt Q z))) _ (dimAtMost_of_affineDim_le _ (cut _ qr))
    rintro x ⟨qx,fx,qz,_⟩
    exact ⟨qx,fx,(quadricPolar_evaluation quad x z).symm.trans qz⟩
  have qzero := not_ne_iff.mp qr
  have fr : gradientAt F z≠0 := fun fzero ↦ nz (node ⟨⟨on.1 0,fun i ↦ congrFun qzero i⟩,
    ⟨on.1 1,fun i ↦ congrFun fzero i⟩⟩)
  let D := polar F z
  let fs : Fin 3 → Poly k n := ![Q,F,D]
  have zeroQ (x : Vec k n) : eval x (polar Q z)=0 := by rw [quadricPolar_evaluation quad,qzero];simp [linForm]
  have small : dimAtMost (singularCI fs) (n-3:ℕ) := by
    let E := homogeneousSection Q F (linForm (gradientAt F z))
    have base : dimAtMost (singularCI ![Q,F]) (n-3:ℕ) := dimAtMost_of_affineDim_le _
      ((affineDim_le_of_dimAtMost sing).trans (by exact_mod_cast (show 1≤n-3 by omega)))
    apply dimAtMost_subset (T:=singularCI ![Q,F] ∪ E) _ (dimAtMost_union base (dimAtMost_of_affineDim_le _ (cut _ fr)))
    intro x hx
    have qx : eval x Q=0 := hx.1 0
    have fx : eval x F=0 := hx.1 1
    have dz : eval x D=0 := hx.1 2
    by_cases low : (jacobian ![Q,F] x).rank<2
    · exact Or.inl ⟨by simpa [Fin.forall_fin_succ] using And.intro qx fx,low⟩
    refine Or.inr ⟨qx,fx,?_⟩
    by_contra transverse
    have ng : x ⬝ᵥ gradientAt F z≠0 := by simpa [linForm,dotProduct,mul_comm] using transverse
    have nn : eval x (polar D z)≠0 := by
      rw [show D=polar F z from rfl,secondPolarValue cubic,cubicHessian_triple_swap cubic x z z,cubicHessian_mul_self cubic,
        dotProduct_smul]
      exact mul_ne_zero (NeZero.ne (2:k)) ng
    exact (Nat.not_le_of_lt hx.2) (polarTangent_thirdRank D x z low (zeroQ x) dz nn)
  have zeros : ∀ i,eval 0 (fs i)=0 := by
    intro i;fin_cases i
    · change eval 0 Q=0;rw [eval_zero];exact quad.coeff_eq_zero (by simp)
    · change eval 0 F=0;rw [eval_zero];exact cubic.coeff_eq_zero (by simp)
    · change eval 0 (polar F z)=0;rw [eval_zero];exact (cubicPolar_homogeneous cubic z).coeff_eq_zero (by simp)
  have expected := equationSystemDimension_of_singular (by omega : 3≤n) fs zeros small
  apply dimAtMost_subset (T:={x | ∀ i,eval x (fs i)=0}) _ (dimAtMost_of_affineDim_le _ expected.le)
  rintro x ⟨qx,fx,_,dz⟩;simpa [fs,Fin.forall_fin_succ] using And.intro qx (And.intro fx dz)

/-- Exceptional affine frequencies are the projection of all exceptional
homogeneous normals. Projection keeps the geometric parameter, giving
codimension two and a fixed complexity bound for the full pencil. -/
theorem fourPolar_isolatedPencilJump (m : ℕ) (width : 4≤m) :
    ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)] (Q F : Poly k (m+1)),
      Q.IsHomogeneous 2 → F.IsHomogeneous 3 →
      dimAtMost {x | eval x Q=0 ∧ eval x F=0} (m+1-2:ℕ) →
      dimAtMost (singularCI ![Q,F]) 1 → fourPolarCommonCritical Q F⊆{0} →
      ∃ S : Set (Vec k m), complexity S b ∧ codimAtLeast S 2 ∧
        ∀ v∉S, ∀ t : k, dimAtMost (polarFrequencySingular Q F (Fin.snoc v t)) 1 := by
  obtain ⟨a,jump⟩ := polarFrequencyJump_complexity (m+1)
  obtain ⟨b,image⟩ := parametrizedImage_complexity (m+1) 0 m a 1
  refine ⟨b,?_⟩
  intro k _ _ _ _ Q F quad cubic dim sing node
  let T := polarFrequencyJump Q F 1
  let P (i : Fin m) : Poly k ((m+1)+0) := X (i.castSucc.castAdd 0)
  let S := parametrizedImage T P
  have value (x : Vec k (m+1)) (t : Vec k 0) : (fun i ↦ eval (Fin.append x t) (P i))=x ∘ Fin.castSucc := by
    funext i; simp only [P,eval_X,Fin.append_left,Function.comp_apply]
  refine ⟨S,image k T P (jump k Q F (quad.totalDegree_le.trans (by decide)) cubic.totalDegree_le 1)
    (fun i ↦ by simp [P]),?_,?_⟩
  · have cod := fourPolar_isolatedFrequencyJump (by omega) quad cubic dim sing node
    rcases cod with empty|⟨_,cap⟩
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr (fun x ⟨y,hy,_⟩ ↦
        (Set.eq_empty_iff_forall_notMem.mp empty y) hy))
    · refine Or.inr ⟨by omega,?_⟩
      have ds := parametrizedImage_dimension T P
      rw [Nat.cast_zero,add_zero] at ds
      apply ds.trans
      simpa only [show m+1-3=m-2 by omega] using cap
  · intro v out t
    by_contra high
    exact out ⟨Fin.snoc v t,Or.inr high,Fin.elim0,(value _ _).trans (funext fun i ↦ Fin.snoc_castSucc ..)⟩

end DimensionGrowth
