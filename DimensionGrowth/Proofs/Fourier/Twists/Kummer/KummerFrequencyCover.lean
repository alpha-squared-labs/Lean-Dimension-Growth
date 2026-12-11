/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistExceptionalLocus
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientMarkedProjection
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarKernelPairs
import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry

/-! The quadratic cover used in the eight-variable endpoint estimates, in the original joint
parameter space. Taking a square root adds one fibre coordinate and leaves
every Fourier frequency unchanged. All dimension statements apply to the
given constructible fibres, including nonclosed ones. -/

@[expose] public noncomputable section
open scoped Classical
open MvPolynomial
namespace DimensionGrowth.Twists

variable {k : Type} [Field k] {p n m b : ℕ} (T : Twists k p n m)

def withoutKummer : Twists k p n m := { T with unit := 1 }

def kummerCover : Twists k p (n+1) m where
  domain z := {y | Fin.init y ∈ T.domain z ∧
    y (Fin.last n)^2 = eval (Fin.append z (Fin.init y)) (geometric T.unit)}
  phase := rename Fin.castSucc T.phase
  outputs i := rename Fin.castSucc (T.outputs i)

omit [Field k] in
private theorem init_append (z : Vec k p) (y : Vec k (n+1)) :
    Fin.init (n:=p+n) (Fin.append (m:=p) (n:=n+1) z y) = Fin.append z (Fin.init y) := by
  rw [← Fin.snoc_init_self y, Fin.append_snoc, Fin.init_snoc, Fin.init_snoc]

private theorem eval_cover {K : Type} [Field K] (φ : k →+* K)
    (P : Poly k (p+n)) (z : Vec K p) (y : Vec K (n+1)) :
    eval (Fin.append z y) (map φ (rename Fin.castSucc P)) =
      eval (Fin.append z (Fin.init y)) (map φ P) := by
  rw [map_rename, eval_rename]
  exact congrArg (fun t ↦ eval t (map φ P)) (init_append z y)

theorem kummerCover_outputs (z : Vec (Alg k) p) (y : Vec (Alg k) (n+1)) :
    T.kummerCover.D z y = T.D z (Fin.init y) :=
  funext fun i ↦ eval_cover (algebraMap k (Alg k)) (T.outputs i) z y

theorem kummerCover_phase_eval (z : Vec (Alg k) p) (w : Vec (Alg k) m) (y : Vec (Alg k) (n+1)) :
    eval y (T.kummerCover.phasePolynomial z w) = eval (Fin.init y) (T.phasePolynomial z w) := by
  rw [T.kummerCover.phasePolynomial_eval,T.phasePolynomial_eval,T.kummerCover_outputs]
  exact congrArg (fun a ↦ a + dot w (T.D z (Fin.init y))) (eval_cover (algebraMap k (Alg k)) T.phase z y)

theorem kummerCover_fibre_finite (z : Vec (Alg k) p) (x : Vec (Alg k) n) :
    {y ∈ T.kummerCover.domain z | Fin.init y=x}.Finite := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (eval (Fin.append z x) (geometric T.unit)) (by decide : 0<2)
  apply (Set.toFinite ({Fin.snoc x a, Fin.snoc x (-a)} : Set (Vec (Alg k) (n+1)))).subset
  rintro y ⟨hy,hx⟩
  have square := hy.2
  rw [hx,← ha,sq_eq_sq_iff_eq_or_eq_neg] at square
  have form := (Fin.snoc_init_self y).symm
  rw [hx] at form
  rcases square with h | h <;> rw [h] at form <;> simp [form]

theorem kummerCover_finiteFibres (finite : T.finiteFibres) : T.kummerCover.finiteFibres := by
  intro z v
  apply Set.Finite.of_finite_fibers Fin.init
  · apply (finite z v).subset
    rintro x ⟨y,hy,rfl⟩
    exact ⟨hy.1.1,(T.kummerCover_outputs z y).symm.trans hy.2⟩
  · intro x _
    exact (T.kummerCover_fibre_finite z x).subset fun _ h ↦ ⟨h.1.1,h.2⟩

private theorem domain_complexity (size : T.size b) : complexity (joint T.domain) (p+n+b) := by
  let K := Alg k
  let L : Vec K (p+n) →ₗ[K] Vec K ((p+m)+n) := LinearMap.pi <|
    Fin.append (Fin.append (fun i ↦ LinearMap.proj (i.castAdd n)) (fun _ ↦ 0))
      (fun i ↦ LinearMap.proj (i.natAdd p))
  convert complexity_linearPullback L size.2.2.2.1.1 using 1
  ext x
  change back x ∈ T.domain (front x) ↔ back (L x) ∈ T.domain (front (front (L x)))
  have head : front (n:=m) (front (n:=n) (L x))=front x := by
    funext i
    change (Fin.append (Fin.append _ _) _ ((i.castAdd m).castAdd n) : Vec K (p+n) →ₗ[K] K) x = _
    simp only [Fin.append_left,LinearMap.proj_apply]
    rfl
  have tail : back (m:=p+m) (L x)=back x := by
    funext i
    change (Fin.append _ _ (i.natAdd (p+m)) : Vec K (p+n) →ₗ[K] K) x = _
    rw [Fin.append_right]
    rfl
  rw [head,tail]

private theorem domain_stable (size : T.size b) (σ : Alg k ≃ₐ[k] Alg k) z x :
    extendVec σ.toRingHom x∈T.domain (extendVec σ.toRingHom z) ↔ x∈T.domain z := by
  have h := (size.2.2.2.2 σ (Fin.append z (0 : Vec (Alg k) m)) x).1
  change _ ∈ T.domain (front _) ↔ x∈T.domain (front _) at h
  rwa [show front (n:=m) (Fin.append z (0 : Vec (Alg k) m))=z from funext (Fin.append_left z 0),
    show front (n:=m) (extendVec σ.toRingHom (Fin.append z (0 : Vec (Alg k) m)))=extendVec σ.toRingHom z
      from funext fun i ↦ congrArg σ (Fin.append_left ..)] at h

private theorem rootEquation (z : Vec (Alg k) (p+(n+1))) :
    z (Fin.last (p+n))^2 - eval (Fin.init z) (geometric T.unit) =
      eval z (X (Fin.last (p+n))^2 - rename Fin.castSucc (geometric T.unit)) := by
  simp only [map_sub,map_pow,eval_X,eval_rename]
  rfl

private def coverBudget (p n b : ℕ) : ℕ :=
  let u := (p+n+1)+(p+n+b)
  let v := (p+n+1)+(b+2)+1
  u+v+u*v

private theorem coverDomain_complexity (size : T.size b) :
    complexity (joint T.kummerCover.domain) (coverBudget p n b) := by
  let P := X (Fin.last (p+n))^2 - rename Fin.castSucc (geometric T.unit)
  let Z : Chart (Alg k) (p+n+1) := ⟨[P],[]⟩
  have bound : Z.bounded (b+2) := by
    refine ⟨by simp [Z],?_⟩
    intro Q hQ
    obtain rfl : Q=P := by simpa [Z] using hQ
    apply (totalDegree_sub ..).trans (max_le _ _)
    · simp
    · apply (totalDegree_rename_le ..).trans
      simpa only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective] using
        (size.2.2.1.trans (Nat.le_add_right b 2))
  have base := (T.domain_complexity size).pullCoordinates Fin.castSucc
  convert base.inter (Chart.complexity_carrier bound) using 1 <;> try rfl
  ext y
  obtain ⟨⟨z,x⟩,rfl⟩ := (Fin.appendEquiv (α:=Alg k) p (n+1)).surjective y
  change (_∈T.kummerCover.domain _) ↔ _ ∈ _ ∩ Z.carrier
  change (Fin.append z x) ∈ joint T.kummerCover.domain ↔
    Fin.init (Fin.append (m:=p) (n:=n+1) z x) ∈ joint T.domain ∧ Fin.append z x ∈ Z.carrier
  simp only [joint, Set.mem_ofPred_eq, Fin.append_right, Fin.append_left, kummerCover]
  rw [init_append]
  have last : Fin.append (m:=p) (n:=n+1) z x (Fin.last (p+n))=x (Fin.last n) := Fin.append_right z x (Fin.last n)
  simp only [Z,Chart.carrier,
    List.mem_singleton,forall_eq,List.not_mem_nil,false_implies,forall_const,and_true,P]
  change (_ ∧ _) ↔
    ((fun i ↦ (Fin.append z (Fin.init x)) (i.natAdd p))∈T.domain
      (fun i ↦ (Fin.append z (Fin.init x)) (i.castAdd n)) ∧
      eval (Fin.append (m:=p) (n:=n+1) z x) P=0)
  simp only [Fin.append_left,Fin.append_right,P]
  rw [←T.rootEquation,last,init_append,sub_eq_zero]

theorem size_mono {B : ℕ} (small : T.size b) (le : b≤B) : T.size B :=
  ⟨small.1.trans le,fun i ↦ (small.2.1 i).trans le,small.2.2.1.trans le,
    ⟨small.2.2.2.1.1.enlarge le,small.2.2.2.1.2.1.enlarge le,small.2.2.2.1.2.2.1.enlarge le,
      small.2.2.2.1.2.2.2⟩,small.2.2.2.2⟩

private theorem coverSizes_fixed (p n m b : ℕ) : ∃ B, ∀ (k : Type) [Field k]
    (T : Twists k p n m), T.size b → T.withoutKummer.size B ∧ T.kummerCover.size B := by
  obtain ⟨a,base⟩ := polynomialTwists_size p n m (p+n+b) b
  obtain ⟨c,cover⟩ := polynomialTwists_size p (n+1) m (coverBudget p n b) b
  refine ⟨max a c,?_⟩
  intro k _ T size
  have stable := T.domain_stable size
  have untwisted := base k T.withoutKummer rfl (T.domain_complexity size)
    size.1 size.2.1 stable
  have covered := cover k T.kummerCover rfl (T.coverDomain_complexity size)
    ((totalDegree_rename_le ..).trans size.1) (fun i ↦ (totalDegree_rename_le ..).trans (size.2.1 i)) (by
      intro σ z y
      apply and_congr (stable σ z (Fin.init y))
      have ku := MvPolynomial.map_eval σ.toRingHom (Fin.append z (Fin.init y)) (geometric T.unit)
      have fixed : σ.toRingHom.comp (algebraMap k (Alg k))=algebraMap k (Alg k) :=
        RingHom.ext σ.commutes
      rw [geometric,map_map,fixed] at ku
      have coords : σ.toRingHom ∘ Fin.append z (Fin.init y)=
          Fin.append (extendVec σ.toRingHom z) (Fin.init (extendVec σ.toRingHom y)) := by
        funext i
        cases i using Fin.addCases <;> simp [extendVec, Fin.init]
      change (σ (y (Fin.last n)))^2=_ ↔ _
      rw [←coords,geometric,←ku,←map_pow]
      exact σ.injective.eq_iff)
  exact ⟨T.withoutKummer.size_mono untwisted (le_max_left ..),T.kummerCover.size_mono covered (le_max_right ..)⟩

/-- One presentation bound for both untwisted families, chosen before
the field, arities and the coefficients of the unit. -/
theorem kummerCover_sizes (b : ℕ) : ∃ B, ∀ (k : Type) [Field k] (p n m : ℕ)
    (T : Twists k p n m), T.size b → T.withoutKummer.size B ∧ T.kummerCover.size B := by
  choose bound good using fun p n m ↦ coverSizes_fixed p n m b
  let I := Finset.range (b+1)
  refine ⟨I.sup (fun p ↦ I.sup (fun n ↦ I.sup (bound p n))),?_⟩
  intro k _ p n m T size
  have arities := size.2.2.2.1.1.1
  have take {i : ℕ} (h : i≤b) : i∈I := Finset.mem_range.mpr (by omega)
  have le := ((Finset.le_sup (f:=bound p n) (take (by omega : m≤b))).trans
    (Finset.le_sup (f:=fun n ↦ I.sup (bound p n)) (take (by omega : n≤b)))).trans
    (Finset.le_sup (f:=fun p ↦ I.sup (fun n ↦ I.sup (bound p n))) (take (by omega : p≤b)))
  obtain ⟨u,c⟩ := good p n m k T size
  exact ⟨T.withoutKummer.size_mono u le,T.kummerCover.size_mono c le⟩

/-- The coordinate projection of the double cover is surjective and
finite-to-one on each geometric fibre. -/
theorem kummerCover_dimension (size : T.size b) (z : Vec (Alg k) p) :
    affineDim (T.kummerCover.domain z) = affineDim (T.domain z) := by
  let Y := T.kummerCover.domain z
  let L : Vec (Alg k) (n+1) →ₗ[Alg k] Vec (Alg k) n := LinearMap.pi fun i ↦ LinearMap.proj i.castSucc
  have onto : L '' Y=T.domain z := by
    ext x
    constructor
    · rintro ⟨y,h,rfl⟩
      exact h.1
    · intro hx
      obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (eval (Fin.append z x) (geometric T.unit)) (by decide : 0<2)
      refine ⟨Fin.snoc x u,?_,?_⟩
      · change Fin.init (Fin.snoc (α:=fun _ : Fin (n+1) ↦ Alg k) x u)∈_ ∧
          (Fin.snoc (α:=fun _ : Fin (n+1) ↦ Alg k) x u (Fin.last n))^2=_
        simpa only [Fin.init_snoc,Fin.snoc_last] using And.intro hx hu
      · exact Fin.init_snoc (α:=fun _ : Fin (n+1) ↦ Alg k) u x
  obtain ⟨B,good⟩ := kummerCover_sizes b
  have cx := T.kummerCover.baseFibre_complexity (good k p n m T size).2 z
  have bound := constructible_fibre_dimension Y ⟨B,cx⟩ (fun i : Fin n ↦ X i.castSucc) (e:=0) (fun x ↦
    dimAtMost_zero_of_finite ((T.kummerCover_fibre_finite z x).subset fun y h ↦ ⟨h.1,funext fun i ↦ by
      change y i.castSucc=x i
      simpa only [eval_X] using h.2 i⟩))
  simp only [eval_X,Nat.cast_zero,add_zero] at bound
  change affineDim Y ≤ affineDim (L '' Y) at bound
  rw [←onto]
  exact bound.antisymm (linearImage_affineDim_le L Y)

end DimensionGrowth.Twists
