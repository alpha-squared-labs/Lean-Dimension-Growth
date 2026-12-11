/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.Endpoints.QuadricEndpointSplitReduction
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldBadHyperplanes
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagActivePolars

/-! Assemble the marked split flag once its two genuine normal frames
and their common hyperplane have been specialized at the same prime. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- The radical is intrinsic to the span in odd characteristic. In
particular it can be identified on two presentations of the same span
in a residue field. -/
theorem quadricNormalFlag_radicalCriterion {k : Type} [Field k] [NeZero (2:k)] {n R : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) {A S H : Submodule k (Vec k n)}
    (flag : normalFlag F A S H R) (x : Vec k n) :
    x ∈ A ↔ x ∈ S ∧ ∀ y ∈ S, hessian F x *ᵥ y = 0 := by
  constructor
  · intro hx; exact ⟨flag.1 hx,normalFlag_radicalHessian hom flag hx⟩
  · rintro ⟨xs,van⟩
    obtain ⟨_,_,_,v,Q,nv,sym,_,grad,rad,_⟩ := flag
    apply (Set.ext_iff.mp rad x).mpr
    refine ⟨xs,?_⟩
    intro y ys
    have test := van y ys
    rw [cubicHessian_mul_swap hom,normalGradient_hessianPair hom sym grad ys xs] at test
    exact (mul_eq_zero.mp ((smul_eq_zero.mp test).resolve_right nv)).resolve_left (NeZero.ne (2:k))

/-- The distinction certified by the ground comparison also forces the
underlying spans to remain different, as soon as the two full radical
systems have been specialized. -/
theorem quadricEndpoint_distinctSpans_of_distinctFactors {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]
    {n : ℕ} {G : Poly k n} (hom : G.IsHomogeneous 3) (full : effective G = n)
    {A S A' S' H : Submodule k (Vec k n)} (flag : normalFlag G A S H 4) (flag' : normalFlag G A' S' H 4)
    (three : finrank k A = 3) (J J' : Submodule k (Vec k n)) (dim : finrank k J+1=n)
    (dim' : finrank k J'+1=n) (different : J ≠ J') (factor : ∀ a ∈ A, ∀ x ∈ J, eval x (polar G a) = 0)
    (factor' : ∀ a ∈ A', ∀ x ∈ J', eval x (polar G a) = 0) : S ≠ S' := by
  rintro rfl
  have both : A = A' := by
    ext x; exact (quadricNormalFlag_radicalCriterion hom flag x).trans (quadricNormalFlag_radicalCriterion hom flag' x).symm
  exact different (quadricRadical_commonHyperplane_unique hom A J' J (by rw [full,three];omega)
    dim' dim (both ▸ factor') factor)

/-- A split factorization of the reduced ground equation recovers the
ground coordinates of each marked geometric row when their common
pivot belongs to the ground field and survives reduction. -/
theorem quadricEndpoint_groundNormals_of_split {k : Type} [Field k] {n : ℕ}
    (Q : Poly k n) (u v : Vec k n) (nu : u ≠ 0) (nv : v ≠ 0)
    (c : k) (nc : c ≠ 0) (product : Q = C c * (linForm u * linForm v))
    (r : Fin 2 → Vec (Alg k) n) (i : Fin n) (p : k) (np : p ≠ 0)
    (pivot : ∀ a, r a i = algebraMap k (Alg k) p)
    (mask : ∀ x : Vec (Alg k) n, eval x (geometric Q) ≠ 0 ↔ ∀ a, r a ⬝ᵥ x ≠ 0) :
    ∀ a, ∃ y : Vec k n, extendVec (algebraMap k (Alg k)) y = r a := by
  intro a
  let ι := algebraMap k (Alg k)
  let N (t : Vec k n) := (dotProductEquiv (Alg k) (Fin n) (extendVec ι t)).ker
  let J := (dotProductEquiv (Alg k) (Fin n) (r a)).ker
  have ev (t : Vec k n) (x : Vec (Alg k) n) : eval x (geometric (linForm t)) = extendVec ι t ⬝ᵥ x := by
    simp [geometric,linForm,dotProduct,extendVec,ι]
  have cover : (J : Set (Vec (Alg k) n)) ⊆ (N u : Set (Vec (Alg k) n)) ∪ (N v : Set (Vec (Alg k) n)) := by
    intro x hx
    have qz : eval x (geometric Q) = 0 := by
      by_contra nd; exact (mask x).mp nd a hx
    rw [product,geometric,map_mul,map_C,map_mul,map_mul,eval_C,map_mul] at qz
    have vanish := (mul_eq_zero.mp qz).resolve_left ((map_ne_zero ι).mpr nc)
    change eval x (geometric (linForm u)) * eval x (geometric (linForm v)) = 0 at vanish
    rw [ev,ev,mul_eq_zero] at vanish
    exact vanish
  have chooseRow (t : Vec k n) (nt : t ≠ 0) (sub : J ≤ N t) : ∃ y : Vec k n, extendVec ι y = r a := by
    have cross (j) : ι p * ι (t j) = r a j * ι (t i) := by
      let x : Vec (Alg k) n := r a i • Pi.single j 1 - r a j • Pi.single i 1
      have on : x ∈ J := by change r a ⬝ᵥ x=0; simp [x,dotProduct_sub,dotProduct_smul,mul_comm]
      have zero := sub on
      change extendVec ι t ⬝ᵥ x = 0 at zero
      rw [show x = _ from rfl,dotProduct_sub,dotProduct_smul,dotProduct_smul,
        dotProduct_single,dotProduct_single,mul_one,mul_one,smul_eq_mul,smul_eq_mul,sub_eq_zero,pivot] at zero
      exact zero
    have non : t i ≠ 0 := by
      intro zero
      apply nt
      funext j
      apply ι.injective
      change ι (t j) = ι 0
      rw [map_zero]
      have eq := cross j
      rw [zero,map_zero,mul_zero] at eq
      exact (mul_eq_zero.mp eq).resolve_left ((map_ne_zero ι).mpr np)
    refine ⟨fun j ↦ p*t j/t i,funext fun j ↦ ?_⟩
    change ι (p*t j/t i) = r a j
    rw [map_div₀,map_mul,div_eq_iff ((map_ne_zero ι).mpr non)]
    exact cross j
  rcases AddSubgroupClass.subset_union.mp cover with h|h
  · exact chooseRow u nu h
  · exact chooseRow v nv h

/-- Over a split residue field, the two reduced normals from the
comparison minor furnish the endpoint pair required by the local row
theorem. Its two traces in the flag hyperplane are the sum of the
actual two spans. -/
theorem quadricEndpoint_splitFlagSection {k : Type} [Field k] [NeZero (2:Alg k)] {n : ℕ}
    {G : Poly (Alg k) n} (hom : G.IsHomogeneous 3) (full : effective G = n)
    (H : Submodule (Alg k) (Vec (Alg k) n))
    (A S : Fin 2 → Submodule (Alg k) (Vec (Alg k) n)) (flags : ∀ t, normalFlag G (A t) (S t) H 4)
    (width : ∀ t, finrank (Alg k) (S t) + 3 = n) (three : ∀ t, finrank (Alg k) (A t) = 3)
    (r : Fin 2 → Vec (Alg k) n) (nz : ∀ t, r t ≠ 0) (split : ∀ t, ∃ v : Vec k n, extendVec (algebraMap k (Alg k)) v = r t)
    (apart : (dotProductEquiv (Alg k) (Fin n) (r 0)).ker ≠ (dotProductEquiv (Alg k) (Fin n) (r 1)).ker)
    (off : ∀ t, (dotProductEquiv (Alg k) (Fin n) (r t)).ker ≠ H)
    (van : ∀ t a, a ∈ A t → ∀ x : Vec (Alg k) n, r t ⬝ᵥ x = 0 → eval x (polar G a) = 0) :
    ∃ P : SplitQuadricEndpointPair G (A 0) (S 0) H 4, P.otherRadical = A 1 ∧ P.otherSpan = S 1 ∧
      P.first = (dotProductEquiv (Alg k) (Fin n) (r 0)).ker ∧ P.second = (dotProductEquiv (Alg k) (Fin n) (r 1)).ker ∧
      P.first ⊓ H = S 0 ⊔ S 1 ∧ P.second ⊓ H = S 0 ⊔ S 1 := by
  let J := fun t ↦ (dotProductEquiv (Alg k) (Fin n) (r t)).ker
  have dim (t) : finrank (Alg k) (J t) + 1 = n := by
    simpa [J] using Module.Dual.finrank_ker_add_one_of_ne_zero ((dotProductEquiv (Alg k) (Fin n)).map_ne_zero_iff.mpr (nz t))
  have fac (t) : ∀ a ∈ A t, ∀ x ∈ J t, eval x (polar G a) = 0 := van t
  have spans := quadricEndpoint_distinctSpans_of_distinctFactors hom full (flags 0) (flags 1)
    (three 0) (J 0) (J 1) (dim 0) (dim 1) apart (fac 0) (fac 1)
  have trace := quadricRadical_factor_sameSection hom full (flags 0) (flags 1) (width 0) (width 1)
    (three 0) (three 1) spans (J 0) (J 1) (dim 0) (dim 1) (off 0) (off 1) (fac 0) (fac 1)
  have out (t) := quadricRadical_commonFactor_fullOutputs hom full (flags t) (width t) (three t) (r t) (nz t) (van t)
  have stable (t) (σ : Alg k ≃ₐ[k] Alg k) :
      extendVec (n:=n) σ.toRingHom '' (J t : Set _) = (J t : Set _) := by
    obtain ⟨v,ev⟩ := split t
    have nv : v ≠ 0 := by rintro rfl; apply nz t; rw [←ev];ext j;exact map_zero _
    let U := (dotProductEquiv k (Fin n) v).ker
    have eq : baseSpace U = J t := by rw [show baseSpace U = _ from normalKernel_baseChange nv,ev]
    rw [←eq];exact congrArg SetLike.coe (geometricPlaneAction_baseSpace σ U)
  have positive : ∃ a ∈ S 1, ∃ x ∈ H, eval x (polar G a) ≠ 0 := by
    have dims : finrank (Alg k) H = finrank (Alg k) (J 1) := Nat.add_right_cancel ((flags 1).2.2.1.trans (dim 1).symm)
    have notle : ¬ H ≤ J 1 := fun incl ↦ off 1 (Submodule.eq_of_le_of_finrank_eq incl dims).symm
    obtain ⟨x,hx,away⟩ := Set.not_subset.mp notle
    let l := dotProductEquiv (Alg k) (Fin n) (r 1)
    obtain ⟨a,ha,sq⟩ := (out 1).2 l (out 1).1
    exact ⟨a,(flags 1).1 ha,x,hx,sq x ▸ mul_ne_zero (show l x ≠ 0 from away) (show l x ≠ 0 from away)⟩
  exact ⟨⟨rfl,three 0,A 1,S 1,spans.symm,flags 1,width 1,three 1,positive,J 0,J 1,apart,dim 0,dim 1,off 0,
    off 1,(out 0).1,(out 1).1,fac 0,fac 1,trace.1.trans trace.2.symm,stable 0,stable 1⟩,rfl,rfl,rfl,rfl,trace⟩

end DimensionGrowth
