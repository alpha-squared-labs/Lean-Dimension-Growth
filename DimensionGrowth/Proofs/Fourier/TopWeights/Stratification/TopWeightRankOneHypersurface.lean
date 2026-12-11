/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightRankOneGrid
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonHypersurfaceCount
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! A rank-one pure piece on a geometrically integral hypersurface contributes
a fourth moment of the dimension predicted by `Claim.detectTopWeight`. -/

public noncomputable section
open scoped Classical
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] {p n : ℕ} (H : EtaleData) (trace : Claim.traceAndWeights H)
  (A : Phase k p n) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (defined : A.definedOver)
  (bounded : ∃ b,A.bounded b) (nt : ψ ≠ 1)

include trace odd defined bounded nt

/-- A cofinal lower point count for a rank-one top-weight stratum gives its
full dimension contribution to the exponent of the original fourth moment. -/
theorem topWeight_rankOne_pointCountExponent (i d : ℕ) (a : ℤ) (S V : Set (Vec (Alg k) p))
    (sub : S ⊆ V) (one : ∀ z∈S,H.weightRank A ψ z i i=1)
    (cut : ∀ z∈S,∀ j>i,H.rank A ψ z j=0)
    (ranks : ∃ R : ℕ,∀ z∈S,∑ t∈Finset.range (2*n+1),H.rank A ψ z t≤R)
    (points : ∃ c : ℝ,0<c ∧ ∀ M : ℝ,∃ E : TopWeightExtension k,M≤residueSize E.carrier ∧
      c*residueSize E.carrier^d≤((E.points S).card:ℝ))
    (moment : ∃ C : ℝ, ∀ E : TopWeightExtension k,
      ∑ x : Vec E.carrier p,V.indicator (fun _ ↦ ‖extensionSum A E.embedding ψ x‖^4) (extendVec E.embedding.toRingHom x)
        ≤ C*residueSize E.carrier^a) : (d:ℤ)+2*i≤a := by
  obtain ⟨R,rank⟩ := ranks
  obtain ⟨c,hc,pts⟩ := points
  obtain ⟨C,fourth⟩ := moment
  obtain ⟨E,large,count⟩ := pts (max 1 (max ((2*(R:ℝ))^2) (16*C/c+1)))
  let Q := residueSize E.carrier
  have q : 1≤Q := (le_max_left ..).trans large
  have pos : 0<Q := zero_lt_one.trans_le q
  have rr : (2*(R:ℝ))^2≤Q := (le_max_left ..).trans ((le_max_right ..).trans large)
  have sqrt : 2*(R:ℝ)≤Real.sqrt Q := (Real.le_sqrt (by positivity) pos.le).mpr rr
  have grid := topWeight_rankOne_gridFourth H trace A ψ odd defined bounded nt E (E.points S) i
    (fun _ hx ↦ one _ (E.mem_points.mp hx)) (fun _ hx ↦ cut _ (E.mem_points.mp hx)) (fun _ hx ↦ by
      apply le_trans _ sqrt
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (rank _ (E.mem_points.mp hx))) (by norm_num))
  have upper : ∑ x∈E.points S,‖extensionSum A E.embedding ψ x‖^4≤C*residueSize E.carrier^a := by
    apply le_trans _ (fourth E)
    rw [TopWeightExtension.points,Finset.sum_filter]
    apply Finset.sum_le_sum
    intro x _
    by_cases here : extendVec E.embedding.toRingHom x∈S
    · rw [ite_eq_left here,Set.indicator_of_mem (sub here)]
    · rw [ite_eq_right here]
      exact Set.indicator_nonneg (fun _ _ ↦ by positivity) _
  have cmp : c*Q^(d+2*i)≤16*C*Q^a := calc
    _ = (c*Q^d)*Q^(2*i) := by rw [pow_add]; ring
    _ ≤ ((E.points S).card:ℝ)*Q^(2*i) := mul_le_mul_of_nonneg_right count (pow_nonneg pos.le _)
    _ ≤ _ := grid.trans (by simpa [Q,mul_assoc] using mul_le_mul_of_nonneg_left upper (by norm_num : (0:ℝ)≤16))
  by_contra fail
  have gap : a+1≤(d+2*i:ℕ) := by push_cast; omega
  have pow : Q^a*Q≤Q^(d+2*i) := by
    rw [←zpow_add_one₀ pos.ne',←zpow_natCast]
    exact zpow_le_zpow_right₀ q gap
  have enough : c*(Q^a*Q)≤16*C*Q^a := (mul_le_mul_of_nonneg_left pow hc.le).trans cmp
  have big : 16*C/c+1≤Q := (le_max_right ..).trans ((le_max_right ..).trans large)
  have strict : 16*C<c*Q := by have := (div_lt_iff₀ hc).mp (show 16*C/c<Q by linarith); linarith
  have back := mul_lt_mul_of_pos_right strict (show 0<Q^a from zpow_pos pos _)
  linarith only [enough,back]

omit trace odd defined bounded nt

section Hypersurface

variable {u : ℕ} (P : Poly k (u+2))

omit [Fintype k] in
/-- The original geometric equation cuts out exactly the zero grid of its base
change, and stays absolutely irreducible over every chosen finite extension. -/
theorem topWeight_hypersurfaceGrid (irr : Irreducible (geometric P)) (E : TopWeightExtension k) :
    let F := map (algebraMap k E.carrier) P
    Irreducible (geometric F) ∧ F.totalDegree=P.totalDegree ∧
      (E.points {z | eval z (geometric P)=0}).card=({x | eval x F=0} : Set _).ncard := by
  let := E.embedding.toRingHom.toAlgebra
  let : IsScalarTower k E.carrier (Alg k) := IsScalarTower.of_algebraMap_eq' E.embedding.comp_algebraMap.symm
  let : IsAlgClosure E.carrier (Alg k) :=
    ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K:=k) (A:=Alg k) E.carrier⟩
  let σ := IsAlgClosure.equiv E.carrier (Alg E.carrier) (Alg k)
  let F := map (algebraMap k E.carrier) P
  change Irreducible (geometric F) ∧ F.totalDegree=_ ∧ _
  refine ⟨?_,?_,?_⟩
  · apply (MulEquiv.irreducible_iff (mapEquiv (Fin (u+2)) σ.toRingEquiv).toMulEquiv).mp
    change Irreducible (map σ.toRingHom (map (algebraMap E.carrier (Alg E.carrier)) (map (algebraMap k E.carrier) P)))
    rw [map_map,map_map]
    have compat : (σ.toRingHom.comp (algebraMap E.carrier (Alg E.carrier))).comp (algebraMap k E.carrier)=algebraMap k (Alg k) :=
      RingHom.ext fun x ↦ (σ.commutes (algebraMap k E.carrier x)).trans (E.embedding.commutes x)
    rw [compat]
    exact irr
  · simp only [F,totalDegree,support_map_of_injective _ (algebraMap k E.carrier).injective]
  · rw [←Set.ncard_coe_finset]
    congr 1
    ext x
    change x∈E.points _ ↔ _
    rw [E.mem_points]
    change eval (E.embedding ∘ x) (geometric P)=0 ↔ eval x F=0
    have eq : map E.embedding.toRingHom F=geometric P := by
      dsimp only [F,geometric]
      rw [map_map]
      exact congrArg (fun g : k →+* Alg k ↦ map g P) E.embedding.comp_algebraMap
    change eval (E.embedding.toRingHom ∘ x) (geometric P)=0 ↔ eval x F=0
    rw [←eq,←map_eval,map_eq_zero_iff _ E.embedding.injective]

include trace

/-- A rank-one stratum containing a geometrically integral degree-at-least-two
hypersurface over the finite ground field contributes its full dimension u+1
to the fourth-moment exponent, including every singular hypersurface. -/
theorem topWeight_rankOne_hypersurfaceExponent (A : Phase k (u+2) n) (ψ : AddChar k ℂ)
    (odd : ringChar k≠2) (defined : A.definedOver) (bounded : ∃ b,A.bounded b) (nt : ψ≠1)
    (i : ℕ) (a : ℤ) (V : Set (Vec (Alg k) (u+2))) (irr : Irreducible (geometric P)) (degree : 2≤P.totalDegree)
    (sub : {z | eval z (geometric P)=0} ⊆ V)
    (one : ∀ z,eval z (geometric P)=0 → H.weightRank A ψ z i i=1)
    (cut : ∀ z∈V,∀ j>i,H.rank A ψ z j=0)
    (ranks : ∃ R : ℕ,∀ z,eval z (geometric P)=0 → ∑ t∈Finset.range (2*n+1),H.rank A ψ z t≤R)
    (moment : ∃ C : ℝ,∀ E : TopWeightExtension k,
      ∑ x : Vec E.carrier (u+2),V.indicator (fun _ ↦ ‖extensionSum A E.embedding ψ x‖^4) (extendVec E.embedding.toRingHom x)
        ≤ C*residueSize E.carrier^a) : (u:ℤ)+1+2*i≤a := by
  apply topWeight_rankOne_pointCountExponent H trace A ψ odd defined bounded nt i (u+1) a _ V sub one
    (fun z hz ↦ cut z (sub hz)) ranks _ moment
  obtain ⟨C,hC,estimate⟩ := Marmon.integralAffineHypersurface_lower u P.totalDegree degree
  refine ⟨1/2,by norm_num,fun M ↦ ?_⟩
  obtain ⟨t,ht⟩ := exists_nat_ge (max M ((2*C)^2))
  obtain ⟨E,_,_,htE⟩ := topWeightExtension_throughParameter (0 : Vec (Alg k) 1) t
  let Q := residueSize E.carrier
  have big : max M ((2*C)^2)≤Q := ht.trans (by change (t:ℝ)≤(Fintype.card E.carrier:ℝ); exact_mod_cast htE)
  refine ⟨E,(le_max_left ..).trans big,?_⟩
  obtain ⟨ir,deg,eq⟩ := topWeight_hypersurfaceGrid P irr E
  have main := estimate E.carrier _ deg ir
  rw [eq]
  let N := (({x | eval x (map (algebraMap k E.carrier) P)=0} : Set _).ncard : ℝ)
  change Q^(u+1)≤N+C*Q^u*Real.sqrt Q at main
  change 1/2*Q^(u+1)≤N
  have q : 0≤Q := Nat.cast_nonneg _
  have sqrt := (Real.le_sqrt (by positivity : 0≤2*C) q).mpr ((le_max_right ..).trans big)
  have small := mul_le_mul_of_nonneg_right sqrt (Real.sqrt_nonneg Q)
  rw [←sq,Real.sq_sqrt q] at small
  have h := mul_le_mul_of_nonneg_left small (pow_nonneg q u)
  rw [pow_succ] at main ⊢
  linarith only [h,main]


/-- Both conclusions of `Claim.detectTopWeight`, with unchanged complexity, on an integral
hypersurface whose top-weight stalks have rank one. BETTI supplies the
uniform stalk bound above its characteristic threshold. -/
theorem detectTopWeight_rankOneHypersurface (betti : Claim.uniformBetti H) (b : ℕ) :
    ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k] (u n : ℕ) (P : Poly k (u+2))
    (A : Phase k (u+2) n) (ψ : AddChar k ℂ) (i : ℕ) (a : ℤ),
    p₀<ringChar k → ringChar k≠2 → A.definedOver → A.bounded b → ψ≠1 →
    Irreducible (geometric P) → 2≤P.totalDegree →
    let V := {z | eval z (geometric P)=0}
    complexity V b → (∀ z∈V,H.weightRank A ψ z i i=1) → (∀ z∈V,∀ j>i,H.rank A ψ z j=0) →
    (∃ C : ℝ,∀ (E : Type) [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E]
      (ι : E →ₐ[k] Alg k),∑ x : Vec E (u+2),V.indicator (fun _ ↦ ‖extensionSum A ι ψ x‖^4)
        (extendVec ι.toRingHom x) ≤ C*residueSize E^a) →
    let S := {z | z∈V ∧ H.weightRank A ψ z i i≠0}
    dimAtMost S (a-2*i) ∧ complexity S b := by
  obtain ⟨R,p₀,bound⟩ := betti b
  refine ⟨p₀,?_⟩
  intro k _ _ u n P A ψ i a hp odd defined bounded nt irr deg V cx one cut moment
  obtain ⟨C,fourth⟩ := moment
  have exp := topWeight_rankOne_hypersurfaceExponent H trace P A ψ odd defined ⟨b,bounded⟩ nt i a V
    irr deg (Set.Subset.rfl) one cut ⟨R,fun z _ ↦ (bound k _ _ A ψ hp bounded nt z).1⟩
    ⟨C,fun E ↦ fourth E.carrier E.embedding⟩
  have eq : {z | z∈V ∧ H.weightRank A ψ z i i≠0}=V := Set.ext fun z ↦
    ⟨And.left,fun hz ↦ ⟨hz,(one z hz).trans_ne one_ne_zero⟩⟩
  change dimAtMost _ _ ∧ complexity _ _
  rw [eq]
  refine ⟨?_,cx⟩
  rcases hypersurface_dimAtMost (d:=u+1) irr.ne_zero with empty|⟨r,dim,small⟩
  · exact Or.inl empty
  · exact Or.inr ⟨r,dim,by push_cast at small; omega⟩

end Hypersurface

end DimensionGrowth
