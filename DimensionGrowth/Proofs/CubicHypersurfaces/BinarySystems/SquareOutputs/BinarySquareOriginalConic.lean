/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareOriginalFibres
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.ThreeBinaryDirectionPairs
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeProjectiveCurves
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.TernaryOutputs.NineTernaryUniformSlice
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.PlaneChartHeights

/-! Project the actual translation planes to three original pivot coordinates.
Their projected normals trace a nonsingular conic and their heights are at
most the original Plücker heights. -/
@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth.BinaryOutputCoordinates.SquareFrame

private theorem coordinateLift_height {K : Type} [Field K] [NumberField K] {n r : ℕ}
    (P : Vec K r →ₗ[K] Vec K n) (j : Fin r → Fin n) (left : ∀ v i,P v (j i)=v i)
    (V : Submodule K (Vec K r)) : planeHeight V≤planeHeight (V.map P) := by
  have inject : Function.Injective P := fun a b e ↦ funext (fun i ↦ (left a i).symm.trans ((congrFun e (j i)).trans (left b i)))
  let b := finBasis K V
  let f := Submodule.equivMapOfInjective P inject V
  rw [planeHeight_eq_minors V b,planeHeight_eq_minors (V.map P) (b.map f)]
  let val (c : Fin (finrank K V) → Fin n) := (Matrix.of fun i l ↦ ((b.map f) i : Vec K n) (c l)).det
  let proj (c : Fin (finrank K V) → Fin r) := j ∘ c
  have eq (c : Fin (finrank K V) → Fin r) : (Matrix.of fun i l ↦ (b i : Vec K r) (c l)).det=val (proj c) := by
    apply congrArg Matrix.det
    ext i l
    exact (left (b i) (c l)).symm
  rw [show (fun c : Fin (finrank K V) → Fin r ↦ (Matrix.of fun i l ↦ (b i : Vec K r) (c l)).det)=val ∘ proj from funext eq]
  exact Height.mulHeight_comp_le _ _

/-- A basis of three binary quadrics simultaneously controls the projected
Plücker height for every slope, with constant exactly one. -/
theorem exists_heightConic {K : Type} [Field K] [NumberField K] {n : ℕ} {F : Poly K n}
    {U : Submodule K (Vec K n)} (M : SquareFrame F U) (three : finrank K U=3) :
    ∃ Q : Fin 3 → Poly K 2,(∀ i,(Q i).IsHomogeneous 2) ∧ LinearIndependent K Q ∧
      ∀ t : Vec K 2,t≠0 → Height.mulHeight (fun i ↦ eval t (Q i))≤planeHeight (M.fibrePlane t) := by
  have hn : 3≤n := three ▸ U.finrank_le.trans_eq (finrank_fin_fun K)
  obtain ⟨e,W,eq,_⟩ := subspace_frameChart (r:=3) (s:=n-3) (by omega : 3+(n-3)=n) U three
  let J := chartSectionMap e W
  let h := J.codRestrict U (fun x ↦ eq ▸ LinearMap.mem_range_self J x)
  let coord (i : Fin 3) := e (.inl i)
  have left (x : Vec K 3) (i : Fin 3) : J x (coord i)=x i := by
    change chartVector e x (x ᵥ* entryMatrix W) (e (.inl i))=x i
    simp [chartVector]
  have hi : Function.Injective h := fun _ _ same ↦ chartSectionMap_injective e W (congrArg Subtype.val same)
  let b := Pi.basisFun K (Fin 3)
  let Q := M.D ∘ h ∘ b
  have indep : LinearIndependent K Q := (b.linearIndependent.map' h (LinearMap.ker_eq_bot.mpr hi)).map' M.D
    (LinearMap.ker_eq_bot.mpr M.inj)
  have quad (i) : (Q i).IsHomogeneous 2 := M.quad _
  refine ⟨Q,quad,indep,?_⟩
  intro t nt
  let y (i : Fin 3) := eval t (Q i)
  have yn : y≠0 := fun z ↦ nt ((binaryQuadricBasis_projective Q quad indep).2.1 t |>.mp z)
  let V := (dotProductEquiv K _ y).ker
  have ev (x : Vec K 3) : eval t (M.D (h x))=y ⬝ᵥ x := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum,map_smul,smul_eq_C_mul,map_mul,eval_C]
    exact Finset.sum_congr rfl (fun i _ ↦ mul_comm _ _)
  have same : M.fibrePlane t=V.map J := by
    ext v
    rw [M.fibrePlane_mem_iff]
    constructor
    · rintro ⟨u,rfl,zero⟩
      obtain ⟨x,same⟩ : u.val∈J.range := eq ▸ u.property
      have ux : h x=u := Subtype.ext same
      exact ⟨x,(ev x).symm.trans (ux ▸ zero),same⟩
    · rintro ⟨x,zero,rfl⟩
      exact ⟨h x,rfl,(ev x).trans zero⟩
  rw [same,←planeHeight_dotKernel y yn]
  exact coordinateLift_height J coord left V

/-- Uniform counting of slopes with free-plane Plücker height at most R.
The implied constant is independent of the translation space and its height. -/
theorem smallHeight_slopes (K : Type) [Field K] [NumberField K] :
    ∃ C>(0:ℝ),∀ {n : ℕ} {F : Poly K n} {U : Submodule K (Vec K n)} (M : SquareFrame F U),
      finrank K U=3 → ∀ R≥(1:ℝ),CardBound {s : Point K 2 | planeHeight (M.fibrePlane s.rep)≤R} (C*R) := by
  obtain ⟨c,cp,count⟩ := fixedDegreeProjectiveCurve_count K 2 2 (by decide)
  refine ⟨2*c,by positivity,?_⟩
  intro n F U M three R ro
  obtain ⟨Q,quad,ind,height⟩ := M.exists_heightConic three
  obtain ⟨P,hom,irr,_,van⟩ := threeBinary_outputConic Q quad ind
  obtain ⟨_,nz,desc⟩ := binaryQuadricBasis_projective Q quad ind
  let y (p : Point K 2) (i : Fin 3) := eval p.rep (Q i)
  have ny (p : Point K 2) : y p≠0 := fun z ↦ p.rep_ne_zero ((nz p.rep).mp z)
  let f (p : Point K 2) := Projectivization.mk K (y p) (ny p)
  have inj : Function.Injective f := by
    intro p q eq
    obtain ⟨a,same⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp eq
    obtain ⟨v,sv⟩ := Submodule.mem_span_singleton.mp (desc p.rep q.rep (Submodule.mem_span_singleton.mpr ⟨a,same⟩))
    exact p.mk_rep.symm.trans (((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨v,sv⟩).trans q.mk_rep)
  have into : Set.MapsTo f {s : Point K 2 | planeHeight (M.fibrePlane s.rep)≤R} (atHeight (hypersurface P) (2*R)) := by
    intro s small
    obtain ⟨a,eq⟩ := Projectivization.exists_smul_eq_mk_rep K (y s) (ny s)
    refine ⟨?_,(Projectivization.mulHeight_mk _).le.trans ((height s.rep s.rep_ne_zero).trans ((show planeHeight (M.fibrePlane s.rep)≤R from small).trans (by linarith)))⟩
    change eval (f s).rep P=0
    rw [←show (a:K) • y s=(f s).rep from eq,hom.eval_smul,show eval (y s) P=0 from van s.rep,mul_zero]
  have target := count (Ideal.span {P}) (projectiveIdeal_of_irreducibleForm hom irr (by decide))
    (hypersurface_dimDegree hom irr.ne_zero (by decide)) (2*R) (by linarith)
  rw [idealPoints_span_form] at target
  norm_num at target
  exact ⟨Set.Finite.of_injOn into inj.injOn target.1,(Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn f into inj.injOn target.1)).trans (target.2.trans_eq (by ring))⟩

end DimensionGrowth.BinaryOutputCoordinates.SquareFrame
