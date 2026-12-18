/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldBadHyperplanes
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.NormalHyperplaneCertificate
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-! One four-column certificate works in every dimension. A good hyperplane
contains the projected four columns, even if they do not span it. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
namespace SharpNormal
variable {k : Type} [Field k] {n : ℕ}

def regular (F : Poly k n) := 4 ≤ effective F ∧ dimAtMost (singularCone F) (n-3:ℕ)

def stable (F : Poly k n) (U : Submodule k (Vec k n)) : Prop :=
  ∃ L : Vec k 4 →ₗ[k] Vec k n, LinearMap.range L ≤ U ∧ effective (linearPullback L F) = 4 ∧
    ∀ u ∈ singularCone (linearPullback (cubicInfinity k) (linearPullback L F)), u = 0

private theorem ternaryFrameMap_sum (A : Fin 3 → Vec k n) (y : Vec k 3) :
    ternaryFrameMap A y = ∑ i, y i • A i := by
  funext j
  simp [ternaryFrameMap,mulVec,dotProduct,Finset.sum_apply,mul_comm]

private theorem projectedFrame_boundary [Infinite k] (F : Poly k n) (A : Fin 3 → Vec k n)
    (w a : Vec k n) (j : Fin n) :
    linearPullback (cubicInfinity k) (linearPullback ((tangentDirectionMap a j).comp
      (extendTernaryFrame (ternaryFrameMap A) w)) F) =
        restricted F (fun i ↦ tangentDirectionMap a j (A i)) := by
  rw [restricted_eq_linearPullback]
  apply MvPolynomial.funext
  intro x
  simp [eval_linearPullback,LinearMap.comp_apply,extendTernaryFrame_apply,cubicInfinity,ternaryFrameMap_sum]


theorem projectedCertificate (n : ℕ) (hn : 4 < n) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (F : Poly k n),
      F.IsHomogeneous 3 → Irreducible F → regular F →
      ∃ Q : Poly k n, Q ≠ 0 ∧ Q.totalDegree ≤ D ∧ ∀ a : Vec k n, eval a Q ≠ 0 →
        stable F (LinearMap.ker (dotProductEquiv k _ a)) := by
  obtain ⟨D,certificate⟩ := ternarySection_certificate n (by omega)
  refine ⟨D+12,?_⟩
  intro k _ _ _ F hom irr ⟨rank,sing⟩
  obtain ⟨P,np,degree,test⟩ := certificate k F hom irr.ne_zero sing
  obtain ⟨A,w,hit,full⟩ := extend_smoothTernaryTest F hom rank P np test
  let J := extendTernaryFrame (ternaryFrameMap A) w
  obtain ⟨j,b,fixed⟩ := projectionChart_of_frame J hn
  have cols (i) : A i ∈ LinearMap.range J := by
    refine ⟨cubicInfinity k (Pi.single i 1),?_⟩
    simp [J,extendTernaryFrame_apply,cubicInfinity,ternaryFrameMap_sum,Pi.single_apply,ite_smul]
  have base : (tangentDirectionMap b j).comp J = J := LinearMap.ext fun z ↦ fixed (J z) (LinearMap.mem_range_self J z)
  obtain ⟨x,minor⟩ := (cubic_polarRank_test _ (homogeneous_linearPullback J hom)).mp full
  let M := projectedPolarMatrix j J x F
  let R := projectedTernaryTest P j A
  have nz : eval b (R*M.det) ≠ 0 := by
    rw [map_mul,show R = _ from rfl,projectedTernaryTest_value,show M = _ from rfl,projectedPolarMatrix_det,base]
    simpa only [funext fun i ↦ fixed (A i) (cols i)] using mul_ne_zero hit minor
  have dR : R.totalDegree ≤ D := (projectedTernaryTest_degree P j A).trans degree
  refine ⟨R*M.det,fun z ↦ nz (z ▸ map_zero _),(totalDegree_mul ..).trans (Nat.add_le_add dR
    (projectedPolarMatrix_degree j J x hom)),?_⟩
  intro a nonzero
  rw [map_mul] at nonzero
  let L := (tangentDirectionMap a j).comp J
  have fullL : effective (linearPullback L F) = 4 := (cubic_polarRank_test _ (homogeneous_linearPullback L hom)).mpr
    ⟨x,fun zero ↦ (right_ne_zero_of_mul nonzero) ((projectedPolarMatrix_det j J x F a).trans zero)⟩
  have smooth := test _ ((projectedTernaryTest_value P j A a) ▸ left_ne_zero_of_mul nonzero)
  rw [← projectedFrame_boundary F A w a j] at smooth
  refine ⟨L,?_,fullL,smooth⟩
  rintro y ⟨z,rfl⟩
  change a ⬝ᵥ tangentDirectionMap a j (J z) = 0
  exact (dotProduct_comm ..).trans (tangentDirection_orthogonal a j (J z))

theorem inFrame {K : Type} [Field K] [CharZero K] {n s : ℕ}
    {F : Poly K n} (hom : F.IsHomogeneous 3) {U : Submodule K (Vec K n)}
    (ok : stable (geometric F) (baseSpace U)) (b : Basis (Fin s) K U) :
    geoForm 3 (linearPullback (frameEmbedding b) F) ∧
    regular (geometric (linearPullback (frameEmbedding b) F)) := by
  obtain ⟨T,inside,full,smooth⟩ := ok
  let L := frameEmbedding b
  let J := (L.toMatrix'.map (algebraMap K (Alg K))).mulVecLin
  obtain ⟨inj,rangeJ⟩ := frameEmbedding_baseChange b
  obtain ⟨r,inv⟩ := J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let E := r.comp T
  have lift (u) : J (E u) = T u := by
    obtain ⟨y,hy⟩ := rangeJ.ge (inside (LinearMap.mem_range_self T u))
    change J (r (T u)) = T u
    rw [←hy,show r (J y) = y from DFunLike.congr_fun inv y]
  let G := geometric (linearPullback L F)
  have pull : linearPullback E G = linearPullback T (geometric F) := by
    rw [show G = linearPullback J (geometric F) from linearPullback_baseChange ..]
    exact MvPolynomial.funext fun u ↦ by simp only [eval_linearPullback,lift]
  have eq : linearPullback (E.comp (cubicInfinity (Alg K))) G =
      linearPullback (cubicInfinity (Alg K)) (linearPullback T (geometric F)) := by
    rw [←pull]
    exact MvPolynomial.funext fun u ↦ by simp only [eval_linearPullback,LinearMap.comp_apply]
  have hg := homogeneous_linearPullback L hom
  obtain ⟨irr,dim⟩ := cubicNormal_of_smoothTernary (hg.map (algebraMap K (Alg K)))
    (E.comp (cubicInfinity (Alg K))) (eq.symm ▸ smooth)
  have lower := effective_pullback_le_effective E G
  rw [pull,full] at lower
  exact ⟨⟨hg,irr⟩,lower,dim⟩

end SharpNormal
open SharpNormal

def Claim.cubicRegularHyperplanes : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 4 ≤ m →
    ∃ C > (0:ℝ), ∀ F : Poly K (m+1), geoForm 3 F → regular (geometric F) → ∀ R ≥ (1:ℝ),
      CardBound {U : Submodule K (Vec K (m+1)) | finrank K U = m ∧ planeHeight U ≤ R ∧
        ¬stable (geometric F) (baseSpace U)} (C*R^m)

theorem Result.cubicRegularHyperplanes : Claim.cubicRegularHyperplanes := by
  intro K _ _ m hm
  obtain ⟨d,cert⟩ := projectedCertificate (m+1) (by omega)
  obtain ⟨C,hc,count⟩ := certifiedHyperplanes_count K m d
  refine ⟨C,hc,?_⟩
  intro F geo reg
  obtain ⟨Q,nq,deg,test⟩ := cert (Alg K) (geometric F) (geo.1.map _) geo.2 reg
  apply count Q nq deg
  intro a na bad
  rw [normalKernel_baseChange na] at bad
  exact Classical.byContradiction fun h ↦ bad (test _ h)

end DimensionGrowth
