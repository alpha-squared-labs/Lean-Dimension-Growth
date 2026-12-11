/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineSquareHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SplitPolarFrameHeight
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldConeSingularLifts
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootSingularPair
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputOriginalHeight

/-! If the cubic vanishes on its two-normal kernel, the polar on that
space of a tangent to the radical-axis hyperplane splits. One factor
cuts out the three-normal kernel. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.FiveSingleLine

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

private theorem transversePolar (F : Poly k n) (G : Poly k 4) (cubic : G.IsHomogeneous 3)
    (L : Vec k n →ₗ[k] Vec k 5 × Vec k 4) (sur : Function.Surjective L)
    (form : ∀ v,eval v F=dot (L v).1 (ternarySquareCentreMap (Fin.tail (L v).2))+eval (L v).2 G)
    (p : Vec k n) (off : ¬((L p).2 1=0 ∧ (L p).2 2=0)) :
    ∃ v,(L v).2 1=0 ∧ (L v).2 2=0 ∧ eval v (polar F p)≠0 := by
  let M := fiveSingleLineNormal G cubic
  let t : Vec k 4 := ![0,0,0,1]
  have rep (v) : eval v F=dot (L v).1 (M.mapValue (L v).2)+eval (L v).2 M.residual := by
    rw [fiveSingleLineNormal_value];exact form v
  have base : M.mapValue t=0 := by
    rw [fiveSingleLineNormal_value]
    funext i
    fin_cases i <;> simp [ternarySquareCentreMap,Fin.tail,t]
  have third : M.outputs 3=X 3*X 1 := by
    apply MvPolynomial.funext
    intro x
    simpa [M,NormalForms.mapValue,ternarySquareCentreMap,Fin.tail] using congrFun (fiveSingleLineNormal_value G cubic x) 3
  have fourth : M.outputs 4=X 3*X 2 := by
    apply MvPolynomial.funext
    intro x
    simpa [M,NormalForms.mapValue,ternarySquareCentreMap,Fin.tail] using congrFun (fiveSingleLineNormal_value G cubic x) 4
  by_contra! van
  have value (a : Vec k 5) : (∑ i,a i*eval t (polar (M.outputs i) (L p).2))+eval t (polar G (L p).2)=0 := by
    obtain ⟨v,hv⟩ := sur (a,t)
    have eq := normalModel_basePolar M L rep v p ((congrArg M.mapValue (congrArg Prod.snd hv)).trans base)
    rw [van v (by rw [hv];rfl) (by rw [hv];rfl),hv] at eq
    exact eq.symm
  have zg : eval t (polar G (L p).2)=0 := by simpa using value 0
  have z (i : Fin 5) : eval t (polar (M.outputs i) (L p).2)=0 := by
    simpa [zg,Pi.single_apply,ite_mul] using value (Pi.single i 1)
  apply off
  constructor
  · simpa [third,polar,Fin.sum_univ_succ,smul_eq_C_mul,t] using z 3
  · simpa [fourth,polar,Fin.sum_univ_succ,smul_eq_C_mul,t] using z 4

private theorem relativeQuadricFactor (Q : Poly k n) (quad : Q.IsHomogeneous 2)
    (T R : Submodule k (Vec k n)) (z : Vec k n →ₗ[k] k) (cut : T ⊓ z.ker=R)
    (t : Vec k n) (ht : t∈T) (zt : z t=1) (van : ∀ r∈R,eval r Q=0) :
    ∃ g : Vec k n →ₗ[k] k,∀ x∈T,eval x Q=z x*g x := by
  let a := (quadricHessian k n Q)*ᵥt
  let g := dotProductEquiv k (Fin n) a-eval t Q • z
  refine ⟨g,fun x hx ↦ ?_⟩
  have inR : x+(-z x) • t∈R := cut ▸ (show x+(-z x) • t∈T ⊓ z.ker from
    ⟨T.add_mem hx (T.smul_mem _ ht),by change z (x+(-z x) • t)=0;simp [zt]⟩)
  have h := quadric_normalIncrement quad x ((-z x) • t)
  rw [van _ inR,mulVec_smul,smul_dotProduct,smul_eq_mul,quad.eval_smul] at h
  change eval x Q=z x*(a ⬝ᵥ x-eval t Q*z x)
  dsimp only [a]
  linear_combination -h

/-- A zero restriction to the binary base plane makes its tangential
polar split into two nonzero linear factors over the ground field. -/
theorem zeroRestriction_radicalHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C≥(1:ℝ),∀ (F : Poly K n) (G : Poly K 4) (L : Vec K n →ₗ[K] Vec K 5 × Vec K 4),
      let N := (LinearMap.snd K (Vec K 5) (Vec K 4)).comp L
      let R := ((LinearMap.funLeft K K Fin.succ).comp N).ker
      let T := ((LinearMap.funLeft K K (![1,2] : Fin 2 → Fin 4)).comp N).ker
      let u := (dotProductEquiv K (Fin 4) (gradientAt G (Pi.single 0 1))).comp N
      F.IsHomogeneous 3 → G.IsHomogeneous 3 → Pi.single 0 1∉singularCone G →
      Function.Surjective L →
      (∀ v,eval v F=dot (L v).1 (ternarySquareCentreMap (Fin.tail (L v).2))+eval (L v).2 G) →
      (∀ x∈T,eval x F=0) → planeHeight R≤C*coeffHeight F*planeHeight u.ker*planeHeight T := by
  obtain ⟨b,hb,split⟩ := splitPolar_fieldHeight n
  refine ⟨b^finrank ℚ K,one_le_pow₀ hb,?_⟩
  intro F G L N R T u hom cubic smooth sur form van
  let e : Vec K 4 := Pi.single 0 1
  have read (p) : u p=eval e (polar G (L p).2) := by
    rw [eval_polar_eq_dot_gradient];exact dotProduct_comm (gradientAt G e) ((L p).2)
  have se : gradientAt G e≠0 := fun z ↦ smooth ((cubicHessian_self_zero_iff cubic e).mp
    (by rw [cubicHessian_mul_self cubic,z,smul_zero]))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp se
  obtain ⟨d,hd⟩ := sur (0,Pi.single i 1)
  have nz : u≠0 := by
    intro zero
    have hz := DFunLike.congr_fun zero d
    change gradientAt G e ⬝ᵥ (L d).2=0 at hz
    exact hi (by simpa [hd] using hz)
  have dimH := (Module.Dual.finrank_ker_add_one_of_ne_zero nz).trans (finrank_fin_fun K)
  let B := (LinearMap.funLeft K K (![1,2] : Fin 2 → Fin 4)).comp N
  let P := (LinearMap.funLeft K K Fin.succ).comp N
  have ontoB : Function.Surjective B := by
    intro a
    obtain ⟨v,hv⟩ := sur (0,![0,a 0,a 1,0])
    refine ⟨v,funext fun i ↦ ?_⟩
    change (L v).2 ((![1,2] : Fin 2 → Fin 4) i)=a i
    rw [hv];fin_cases i <;> rfl
  have dimT := B.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ontoB,finrank_top,finrank_fin_fun,finrank_fin_fun] at dimT
  change 2+finrank K T=n at dimT
  have test (v) : v∈T ↔ (L v).2 1=0 ∧ (L v).2 2=0 :=
    ⟨fun h ↦ ⟨congrFun (show B v=0 from h) 0,congrFun (show B v=0 from h) 1⟩,
      fun h ↦ funext fun i ↦ by fin_cases i <;> first | exact h.1 | exact h.2⟩
  obtain ⟨m,hm⟩ := sur (0,e)
  have mt : m∈T := (test m).mpr (by simp [hm,e])
  have mr : Fin.tail (L m).2=0 := by rw [hm];funext i;simp [e,Fin.tail]
  have sub : T≤u.ker := by
    intro p hp
    have eq := (axisPolar cubic L form m p mr).symm.trans (polar_vanishes_on_subspace van hp m mt)
    change u p=0
    rw [read]
    simpa [hm,e] using eq
  obtain ⟨p,f,ph,fp,kf⟩ := relativeHyperplane_equation sub (by omega)
  have off : ¬((L p).2 1=0 ∧ (L p).2 2=0) := fun hz ↦ one_ne_zero (fp.symm.trans
    (show f p=0 from ((kf.symm ▸ (test p).mpr hz) : p∈u.ker ⊓ f.ker).2))
  let z := (LinearMap.proj (R:=K) (φ:=fun _ : Fin 4 ↦ K) 3).comp N
  have kz : T ⊓ z.ker=R := by
    ext x
    rw [Submodule.mem_inf,test]
    exact ⟨fun h ↦ funext fun i ↦ by fin_cases i <;> first | exact h.1.1 | exact h.1.2 | exact h.2,
      fun h ↦ ⟨⟨congrFun (show P x=0 from h) 0,congrFun (show P x=0 from h) 1⟩,congrFun (show P x=0 from h) 2⟩⟩
  obtain ⟨t,ht⟩ := sur (0,![0,0,0,1])
  have tt : t∈T := (test t).mpr (by simp [ht])
  have zt : z t=1 := by change (L t).2 3=1;rw [ht];rfl
  have vanish (r) (hr : r∈R) : eval r (polar F p)=0 := by
    rw [axisPolar cubic L form r p hr,←read,show u p=0 from ph,mul_zero]
  obtain ⟨g,fac⟩ := relativeQuadricFactor (polar F p) (cubicPolar_homogeneous hom p) T R z kz t tt zt vanish
  obtain ⟨v,vx,vy,active⟩ := transversePolar F G cubic L sur form p off
  have vt : v∈T := (test v).mpr ⟨vx,vy⟩
  have gv : g v≠0 := (mul_ne_zero_iff.mp ((fac v vt).symm.trans_ne active)).2
  have both := split K F u.ker T R (T ⊓ g.ker) f z g hom dimH kf kz rfl
    ⟨p,ph,fp.trans_ne one_ne_zero⟩ ⟨t,tt,zt.trans_ne one_ne_zero⟩ ⟨v,vt,gv⟩
    (fun h hh x hx ↦ by rw [hyperplanePolar_on_vanishingPlane f kf p ph fp van hx hh,fac x hx])
  exact (le_mul_of_one_le_right (Height.mulHeight_pos _).le (Height.one_le_mulHeight _)).trans both

end DimensionGrowth.FiveSingleLine
