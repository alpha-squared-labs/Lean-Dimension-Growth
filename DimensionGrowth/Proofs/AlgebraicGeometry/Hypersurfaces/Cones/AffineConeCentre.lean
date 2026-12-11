/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeVertexHeight
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceGeometry
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! The rational affine vertex and the original translated equation in the
smooth cone branch of the ruled affine cubic estimate. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

/-- A vanishing directional derivative gives translation invariance at
every point in characteristic zero. -/
theorem eval_add_vertex (F : Poly k n) {w : Vec k n} (hw : w ∈ vertex F) (x : Vec k n) (b : k) :
    eval (x + b • w) F = eval x F := by
  let L (i) := Polynomial.C (x i) + Polynomial.X * Polynomial.C (w i)
  let P := aeval (R := k) L F
  have zero : (∑ i, w i • pderiv i F) = 0 := hw
  have deriv : P.derivative = 0 := by
    rw [show P = _ from rfl,derivative_aeval]
    have eq := congrArg (aeval (R := k) L) zero
    simpa only [L,Polynomial.derivative_add,Polynomial.derivative_C,Polynomial.derivative_mul,
      Polynomial.derivative_X,one_mul,mul_zero,zero_mul,add_zero,zero_add,map_sum,map_zero,map_smul,
      Polynomial.smul_eq_C_mul,mul_comm] using eq
  have value (t : k) : P.eval t = eval (x+t • w) F := by
    change Polynomial.evalRingHom t (eval₂Hom Polynomial.C L F) = _
    rw [map_eval₂Hom,show (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id k by ext s; simp]
    simp [L,Pi.add_def,Pi.smul_def,smul_eq_mul]
    exact congrArg (fun y : Vec k n ↦ eval y F) (funext fun i ↦ congrArg (x i + ·) (mul_comm (w i) t))
  rw [← value b,← show eval (x+(0:k) • w) F = eval x F by simp,← value 0,
    Polynomial.eq_C_of_derivative_eq_zero deriv,Polynomial.eval_C,Polynomial.eval_C]

/-- A smooth top excludes a nonzero rational vertex on the hyperplane
at infinity of the original cubic. -/
theorem affineCubicClosure_vertexAtInfinity {f : Poly k 3} (deg : f.totalDegree = 3) (smooth : smoothTop f)
    (w : Vec k 4) (hw : w ∈ vertex (affineCubicClosure f 1 0)) (h : w (Fin.last 3) = 0) : w = 0 := by
  let F := affineCubicClosure f 1 0
  have triple := (cubicTriplePoint_iff_vertex (affineCubicClosure_homogeneous f 1 0) w).mpr hw
  have sing := (pointOrder_two_iff_singular F w).mp (Ideal.pow_le_pow_right (by decide : 2 ≤ 3) triple)
  let ι := algebraMap k (Alg k)
  have lifts : ι ∘ w ∈ singularCone (geometric F) := by
    change eval (ι ∘ w) (MvPolynomial.map ι F) = 0 ∧ _
    refine ⟨by rw [← MvPolynomial.map_eval,sing.1,map_zero],fun i ↦ ?_⟩
    change eval (ι ∘ w) (pderiv i (MvPolynomial.map ι F)) = 0
    rw [pderiv_map,← MvPolynomial.map_eval,sing.2 i,map_zero]
  have eq := affineCubicClosure_singularAtInfinity deg smooth _ lifts ((congrArg ι h).trans (map_zero ι))
  exact funext fun i ↦ ι.injective ((congrFun eq i).trans (map_zero ι).symm)

omit [CharZero k] in
private theorem uniqueAffineNormalization (W : Submodule k (Vec k (n+1))) (pos : 0 < finrank k W)
    (noInfinity : ∀ w ∈ W, w (Fin.last n) = 0 → w = 0) : ∃! v : Vec k n, Fin.snoc v 1 ∈ W := by
  obtain ⟨w,nw⟩ := (finrank_pos_iff_exists_ne_zero (R := k) (M := W)).mp pos
  let t := w.val (Fin.last n)
  have nt : t ≠ 0 := fun h ↦ nw (Subtype.ext (noInfinity _ w.property h))
  let u := t⁻¹ • w.val
  let v : Vec k n := Fin.init u
  have chart : Fin.snoc v 1 = u := by
    have last : u (Fin.last n) = 1 := inv_mul_cancel₀ nt
    rw [← last,Fin.snoc_init_self]
  have uv : Fin.snoc v 1 ∈ W := chart ▸ W.smul_mem _ w.property
  refine ⟨v,uv,?_⟩
  intro z hz
  have mem : Fin.snoc z (1:k) - Fin.snoc v 1 ∈ W := W.sub_mem hz uv
  have eq := sub_eq_zero.mp (noInfinity _ mem (by simp only [Pi.sub_apply,Fin.snoc_last,sub_self]))
  funext i; simpa only [Fin.snoc_castSucc] using congrFun eq i.castSucc

/-- The geometric absence of singularities at infinity makes normalization
of the vertex by its last coordinate injective over K. -/
theorem smoothAffineCone_vertex {f : Poly k 3} (deg : f.totalDegree = 3) (smooth : smoothTop f)
    (rank : effective (homogenized f 3) < 4) :
    ∃! v : Vec k 3, Fin.snoc v 1 ∈ vertex (affineCubicClosure f 1 0) := by
  let F := affineCubicClosure f 1 0
  let W := LinearMap.ker (Fintype.linearCombination k (fun i ↦ pderiv i F))
  have rk : effective F + finrank k W = 4 := (vertex_kernel_rank F).2
  have small : effective F < 4 := lt_of_eq_of_lt (affineCubicClosure_effective f).symm rank
  exact uniqueAffineNormalization (n := 3) W (show 0 < finrank k W by omega)
    (affineCubicClosure_vertexAtInfinity deg smooth)

/-- In the original affine coordinates the equation is exactly the
translation of its top form by the normalized vertex. -/
theorem affineCone_translatedEquation {f : Poly k 3} (deg : f.totalDegree = 3) {v : Vec k 3}
    (vertex : Fin.snoc v 1 ∈ vertex (affineCubicClosure f 1 0)) (x : Vec k 3) :
    eval x f = eval (x-v) (homogeneousComponent 3 f) := by
  let F := affineCubicClosure f 1 0
  let y := Fin.snoc (α := fun _ ↦ k) (x-v) 0
  have sum : y + (1:k) • Fin.snoc v 1 = Fin.snoc x 1 := by
    rw [one_smul]; funext i
    cases i using Fin.lastCases with
    | last => simp only [y,Pi.add_apply,Fin.snoc_last,zero_add]
    | cast j => simp [y,Pi.sub_apply]
  have shift := eval_add_vertex F vertex y 1
  rw [sum] at shift
  have affine : eval (Fin.snoc x 1) F = eval x f := by
    simpa only [F,sub_zero,Fin.append_right_eq_snoc,one_pow,one_mul] using affineCubicClosure_point f deg 1 0 x
  have boundary := congrArg (eval (x-v)) (affineCubicClosure_boundary f (1:k) (0 : Vec k 3))
  rw [eval_freezeTrailing,Fin.append_right_eq_snoc,Pi.zero_apply,one_pow,map_one,one_mul] at boundary
  exact affine.symm.trans (shift.trans boundary)

/-- The ruled affine cubic count when the projective vertex is represented by (v,1) and has
relative height at most B^(1/2). -/
theorem affineRuledCubic_boundedVertex (pub : Claim.publishedCounting) (K : Type) [Field K] [NumberField K]
    (ε : ℝ) (hε : 0 < ε) : ∃ C > (0:ℝ), ∀ (f : Poly K 3), f.totalDegree = 3 →
      geoForm 3 (homogeneousComponent 3 f) → ∀ (v : Vec K 3), Fin.snoc v 1 ∈ vertex (affineCubicClosure f 1 0) →
      ∀ B ≥ (2:ℝ), Height.mulHeight (Fin.snoc v 1) ≤ B^(1/2:ℝ) → CardBound (zeroBox f B) (C*B^(1+ε)) := by
  obtain ⟨C,hC,cones⟩ := affineCubic_moderateVertex pub K ε hε
  refine ⟨C,hC,?_⟩
  intro f deg geo v vertex B hB height
  apply (cones _ geo.1 geo.irreducible v B hB height).subset
  exact fun x hx ↦ ⟨hx.1,(affineCone_translatedEquation deg vertex x).symm.trans hx.2⟩

end DimensionGrowth
