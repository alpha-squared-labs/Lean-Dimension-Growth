/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularDeterminantOpen
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! A homogeneous binary mask whose deleted directions are contained
in a bounded degree divisor is an admissible hyperplane deletion. The
marked line may be geometric, while the entire open descends. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.RegularRadical

private theorem lineEquation {K : Type} [Field K] (p : Point K 2) :
    ∃ f : Poly K 2,f.totalDegree≤1 ∧ ∀ t,eval t f=0 ↔ t∈p.submodule := by
  let W := coordinateAnnihilator p.submodule
  have wd := coordinateAnnihilator_rank p.submodule
  rw [p.finrank_submodule] at wd
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp (by change 1≤finrank K (coordinateAnnihilator p.submodule); omega) : W≠⊥)
  let F := dotProductEquiv K (Fin 2) v
  have inc : p.submodule≤F.ker := fun t ht ↦ (mem_coordinateAnnihilator _ _).mp hv t ht
  have fin := F.finrank_ker_add_one_of_ne_zero ((dotProductEquiv K (Fin 2)).map_ne_zero_iff.mpr nv)
  rw [finrank_fin_fun] at fin
  have arithmetic (n : ℕ) (h : n+1=2) : n≤1 := by omega
  have eq : p.submodule=F.ker := Submodule.eq_of_le_of_finrank_le inc ((arithmetic _ fin).trans_eq p.finrank_submodule.symm)
  refine ⟨linForm v,(IsHomogeneous.sum _ _ 1 fun i _ ↦ isHomogeneous_C_mul_X (v i) i).totalDegree_le,fun t ↦ ?_⟩
  rw [eq]
  change eval t (linForm v)=0 ↔ v ⬝ᵥ t=0
  simp [linForm,dotProduct]

/-- The Galois-stable mask is allowed to delete any subset of the roots,
provided some geometric direction is deleted. -/
theorem binaryOpen_of_divisor {k : Type} [Field k] {d : ℕ} (large : 0<d)
    (O : Set (Vec (Alg k) 2)) (origin : (0:Vec (Alg k) 2)∉O)
    (cone : ∀ (a : Alg k),a≠0 → ∀ t : Vec (Alg k) 2,a • t∈O ↔ t∈O)
    (stable : ∀ (σ : Alg k ≃ₐ[k] Alg k) t,extendVec σ.toRingHom t∈O ↔ t∈O)
    (removed : ∃ t : Vec (Alg k) 2,t≠0 ∧ t∉O)
    (D : Poly (Alg k) 2) (hom : D.IsHomogeneous d) (nz : D≠0)
    (support : ∀ t : Vec (Alg k) 2,t∉O → eval t D=0) :
    ∃ H : Submodule (Alg k) (Vec (Alg k) 2),admissibleOpen H O (2+d+1) := by
  obtain ⟨S,cap,roots⟩ := SixRegular.binary_rootLines large hom nz
  let T := S.filter fun p ↦ p.rep∉O
  have remove {t : Vec (Alg k) 2} (nt : t≠0) (ht : t∉O) : ∃ p∈T,t∈p.submodule := by
    obtain ⟨p,hp,inside⟩ := (roots t).mp (support t ht)
    obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp (p.submodule_eq ▸ inside)
    have nonzero : a≠0 := fun h ↦ nt (eq ▸ (by rw [h,zero_smul]))
    exact ⟨p,Finset.mem_filter.mpr ⟨hp,fun hr ↦ ht (eq ▸ (cone a nonzero _).mpr hr)⟩,inside⟩
  obtain ⟨t,nt,ht⟩ := removed
  obtain ⟨p,hp,_⟩ := remove nt ht
  have cover (t : Vec (Alg k) 2) : t∈O ↔ ∀ p∈T,t∉p.submodule := by
    constructor
    · intro ht p hp inside
      obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp (p.submodule_eq ▸ inside)
      by_cases zero : a=0
      · exact origin (by simpa only [←eq,zero,zero_smul] using ht)
      exact (Finset.mem_filter.mp hp).2 ((cone a zero p.rep).mp (eq ▸ ht))
    intro all
    by_contra outside
    by_cases zero : t=0
    · exact all p hp (zero ▸ Submodule.zero_mem _)
    obtain ⟨q,hq,mem⟩ := remove zero outside
    exact all q hq mem
  choose f deg eq using fun p : Point (Alg k) 2 ↦ lineEquation p
  let U : Chart (Alg k) 2 := ⟨[],T.toList.map f⟩
  have card : T.card≤d := (Finset.card_filter_le ..).trans cap
  have bounded : U.bounded d := by
    refine ⟨by simpa [U] using card,?_⟩
    intro F hF
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp (by simpa [U] using hF : F∈T.toList.map f)
    exact (deg p).trans large
  have carrier : U.carrier=O := by
    ext t
    simp [U,Chart.carrier,cover t,eq]
  let planes := T.toList.map Projectivization.submodule
  refine ⟨p.submodule,carrier ▸ Chart.complexity_carrier bounded,planes,
    List.mem_map.mpr ⟨p,by simpa using hp,rfl⟩,by simp [planes]; omega,?_,?_,stable⟩
  · intro H hH
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hH
    rw [q.finrank_submodule]
  · ext x
    simp [planes,cover x]

end DimensionGrowth.RegularRadical
