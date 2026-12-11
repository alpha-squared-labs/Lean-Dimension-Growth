/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalDirectionDivisor
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRayPartition
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayCompatibleScales
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayUniformBounds
import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldSingularPlaneCubic
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface

/-! Actual tangent-compatible centres, including the moving kernel. On a
chart with active quadratic output, each projective direction permits at
most two scales. A frequency outside the all-directions space has at most
r+3 possible directions. -/
public noncomputable section
open Matrix Module MvPolynomial Submodule Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil MaskedRay
variable {k : Type} [Field k] [Fintype k] {N r : ℕ}

@[expose] def actualCentres (P : Pencil k N) (M : EndpointOpen k) (σ : k) (ν : Vec k N) : Finset (Vec k 2) :=
  univ.filter fun t ↦ M.test t ∧ σ • (fun i ↦ eval t (P.b i))+ν∈(P.matrix t).mulVecLin.range

private theorem compatibleScale (P : Pencil k N) (M : EndpointOpen k) (σ : k) (ν : Vec k N)
    (q : Vec k 2) {c : k} (nc : c≠0) (keep : c • q∈actualCentres P M σ ν) :
    M.test q ∧ ν∈rayFrequencySpace P q ∧
      (σ*c^2) • eta P q+radicalRestriction (P.matrix q) ν=0 := by
  obtain ⟨on,⟨x,hx⟩⟩ := (mem_filter.mp keep).2
  let b := fun i ↦ eval q (P.b i)
  have tmp : (P.matrix q)*ᵥ(c • x)=(σ*c^2) • b+ν := by
    change (P.matrix (c • q))*ᵥx=σ • (fun i ↦ eval (c • q) (P.b i))+ν at hx
    rw [P.matrix_smul,smul_mulVec,show (fun i ↦ eval (c • q) (P.b i))=c^2 • b from funext fun i ↦ (P.bquad i).eval_smul _ _,
      smul_smul] at hx
    rwa [mulVec_smul]
  have z : (σ*c^2) • b+ν∈(P.matrix q).mulVecLin.range := ⟨_,tmp⟩
  have cb : (σ*c^2) • b∈rayFrequencySpace P q := mem_sup_right (smul_mem _ _ (mem_span_singleton_self _))
  have both : (σ*c^2) • b+ν∈rayFrequencySpace P q := mem_sup_left z
  refine ⟨(M.smul q nc).mp on,by simpa using (rayFrequencySpace P q).sub_mem both cb,?_⟩
  have vanish := (radicalRestriction_zero_iff _ ((P.sym₀.smul _).add (P.sym₁.smul _)) _).mpr z
  rwa [map_add,map_smul] at vanish

private theorem countByDirections (P : Pencil k N) (M : EndpointOpen k) (σ : k) (ν : Vec k N)
    (G : Finset (Point k 2)) (directions : ∀ γ : Point k 2,M.test γ.rep → ν∈rayFrequencySpace P γ.rep → γ∈G)
    (L : ℕ) (scales : ∀ γ : Point k 2,M.test γ.rep →
      (univ.filter fun c : k ↦ (σ*c^2) • eta P γ.rep+radicalRestriction (P.matrix γ.rep) ν=0).card≤L) :
    (actualCentres P M σ ν).card≤G.card*L := by
  let A (γ : Point k 2) := univ.filter fun c : k ↦ (σ*c^2) • eta P γ.rep+radicalRestriction (P.matrix γ.rep) ν=0
  let B (γ : Point k 2) := if M.test γ.rep then (A γ).image (fun c ↦ c • γ.rep) else ∅
  have cnt (γ) : (B γ).card≤L := by
    by_cases yes : M.test γ.rep
    · rw [show B γ=(A γ).image _ from ite_eq_left yes];exact card_image_le.trans (scales γ yes)
    · simp [B,yes]
  apply (card_le_card (t:=G.biUnion B) ?_).trans
    (card_biUnion_le.trans ((sum_le_sum fun γ _ ↦ cnt γ).trans_eq (by simp)))
  intro t ht
  have nt : t≠0 := fun gone ↦ M.zero (gone ▸ (mem_filter.mp ht).2.1)
  let γ := Projectivization.mk k t nt
  obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep k t nt
  change (a:k) • t=γ.rep at rep
  let c := (a:k)⁻¹
  have nc : c≠0 := inv_ne_zero a.ne_zero
  have eq : c • γ.rep=t := by rw [←rep,smul_smul,inv_mul_cancel₀ a.ne_zero,one_smul]
  have val := compatibleScale P M σ ν γ.rep nc (eq ▸ ht)
  apply mem_biUnion.mpr
  refine ⟨γ,directions γ val.1 val.2.1,?_⟩
  rw [show B γ=(A γ).image _ from ite_eq_left val.1]
  exact mem_image.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,val.2.2⟩,eq⟩

theorem actualCentres_active (P : Pencil k N) (M : EndpointOpen k) (σ : k) (nz : σ≠0)
    (ν : Vec k N) (active : ∀ t,M.test t → eta P t≠0) :
    (actualCentres P M σ ν).card≤(Fintype.card k+1)*2 := by
  let G := (Set.univ : Set (Point k 2)).toFinite.toFinset
  have size : G.card=Fintype.card k+1 := by
    rw [show G.card=Nat.card (Point k 2) by rw [←Set.ncard_univ (Point k 2),Set.ncard_eq_toFinset_card]]
    simpa only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add,Nat.card_eq_fintype_card,add_comm]
      using Projectivization.card_of_finrank k (Vec k 2) (finrank_fin_fun k)
  rw [←size]
  exact countByDirections P M σ ν G (fun _ _ _ ↦ (Set.univ : Set (Point k 2)).toFinite.mem_toFinset.mpr (Set.mem_univ _)) 2
    (fun γ yes ↦ twoScales _ _ (active _ yes) σ nz)

theorem actualCentres_offCurve (P : Pencil k N) (I : Fin r ↪ Fin N) (M : EndpointOpen k)
    (chart : ∀ t,M.test t → (P.matrix t).rank=r ∧ ((P.matrix t).submatrix I I).det≠0)
    (type : (∀ t,M.test t → eta P t=0) ∨ ∀ t,M.test t → eta P t≠0) (ν : Vec k N)
    (miss : ν∉curveFrequencySpace P M.test) (σ : k) (nz : σ≠0) :
    (actualCentres P M σ ν).card≤(r+3)*Fintype.card k ∧
      ((∀ t,M.test t → eta P t≠0) → (actualCentres P M σ ν).card≤(r+3)*2) := by
  obtain ⟨e,H,cap,hom,nh,cut⟩ := frequencyDirectionDivisor P I M.test chart type ν miss
  let D := H*X 0
  have degree : D.IsHomogeneous (e+1) := hom.mul (isHomogeneous_X k _)
  let G := (hypersurface D).toFinite.toFinset
  obtain ⟨_,card⟩ := zeroDimensional_pointCount _ (hypersurface_dimDegree (d:=0) degree (mul_ne_zero nh (X_ne_zero _)) (by omega))
  rw [idealPoints_span_form] at card
  have cost : G.card≤r+3 := (by simpa only [G,←Set.ncard_eq_toFinset_card] using card : G.card≤e+1).trans (by omega)
  have hit (γ : Point k 2) (on : M.test γ.rep) (freq : ν∈rayFrequencySpace P γ.rep) : γ∈G := by
    apply (hypersurface D).toFinite.mem_toFinset.mpr
    change eval γ.rep (H*X 0)=0
    rw [map_mul,cut _ on freq,zero_mul]
  exact ⟨(countByDirections P M σ ν G hit _ (fun _ _ ↦ by exact (univ.filter _).card_le_univ)).trans (Nat.mul_le_mul_right _ cost),
    fun active ↦ (countByDirections P M σ ν G hit 2 (fun γ yes ↦ twoScales _ _ (active _ yes) σ nz)).trans
      (Nat.mul_le_mul_right _ cost)⟩

end DimensionGrowth.MovingRadical
