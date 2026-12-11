/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.PolynomialSums.BinaryCubicImage
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeProjectiveCurves
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.ThreeBinaryDirectionPairs
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.DescentHeight
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! The joint height of an original hyperplane normal and its two pencil
outputs is the height on a twisted cubic in the Segre coordinates. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.BinaryOutputCoordinates

variable {k : Type} [Field k] {n : ℕ}

def completePencilGraph (N : Fin n → Poly k 2) (Q : Fin 2 → Poly k 2) : Prop :=
  Submodule.span k (Set.range (fun z : Fin n × Fin 2 ↦ N z.1 * Q z.2)) =
    homogeneousSubmodule (Fin 2) k 3

theorem pencilGraph_nonzero (N : Fin n → Poly k 2) (Q : Fin 2 → Poly k 2)
    (full : completePencilGraph N Q) {t : Vec k 2} (nz : t≠0) :
    (fun i ↦ eval t (N i))≠0 ∧ (fun i ↦ eval t (Q i))≠0 := by
  obtain ⟨i,hi⟩ : ∃ i,t i≠0 := by by_contra! z; exact nz (funext z)
  let f (z : Fin n × Fin 2) := N z.1*Q z.2
  have ne : ¬∀ j,eval t (f j)=0 := by
    intro all
    have sub : Submodule.span k (Set.range f) ≤ (aeval (R:=k) t).toLinearMap.ker :=
      Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact all j)
    have killed := sub (show (X i : Poly k 2)^3∈Submodule.span k (Set.range f) from
      full.symm ▸ (isHomogeneous_X k i).pow 3)
    exact pow_ne_zero 3 hi (by simpa using (show eval t ((X i)^3)=0 from killed))
  constructor <;> intro zero <;> apply ne <;> intro j
  · change eval t (N j.1*Q j.2)=0
    rw [map_mul,show eval t (N j.1)=0 from congrFun zero _,zero_mul]
  · change eval t (N j.1*Q j.2)=0
    rw [map_mul,show eval t (Q j.2)=0 from congrFun zero _,mul_zero]

theorem pencilGraph_heightCount (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C>(0:ℝ),∀ (N : Fin n → Poly K 2) (Q : Fin 2 → Poly K 2),
      completePencilGraph N Q → ∀ R≥(1:ℝ),
      CardBound {p : Point K 2 | Height.mulHeight (fun i ↦ eval p.rep (N i)) *
        Height.mulHeight (fun i ↦ eval p.rep (Q i))≤2*R} (C*R^(2/3:ℝ)) := by
  classical
  obtain ⟨A,pos,curves⟩ := fixedDegreeProjectiveCurve_count K 3 3 (by decide)
  refine ⟨A*(2:ℝ)^(2/3:ℝ),by positivity,?_⟩
  intro N Q full R one
  let g (i : Fin n × Fin 2) := N i.1*Q i.2
  obtain ⟨B,_,_,cover,ind⟩ := exists_linearIndepOn_extension (linearIndepOn_empty K g)
    (Set.empty_subset (Set.univ : Set (Fin n × Fin 2)))
  let f (i : B) := g i.val
  have span : Submodule.span K (Set.range f)=homogeneousSubmodule (Fin 2) K 3 := by
    rw [←full]
    apply le_antisymm (Submodule.span_mono (by rintro _ ⟨j,rfl⟩;exact ⟨j.val,rfl⟩))
    rw [Submodule.span_le,←Set.image_univ (f:=g),show Set.range f=g '' B from (Set.image_eq_range _ _).symm]
    exact cover
  have size : Fintype.card B=4 := by
    rw [←finrank_span_eq_card (show LinearIndependent K f from ind),span,
      TauCeti.finrank_homogeneousSubmodule_fin_two]
  let e : Fin 4 ≃ B := Fintype.equivOfCardEq (by rw [Fintype.card_fin,size])
  let h := f ∘ e
  have hs : Submodule.span K (Set.range h)=homogeneousSubmodule (Fin 2) K 3 :=
    (congrArg (Submodule.span K) (e.surjective.range_comp f)).trans span
  let I := RingHom.ker (aeval (R:=K) h).toRingHom
  obtain ⟨hi,deg⟩ := binaryCubic_image_degree h hs ⟨0,(ind.comp e e.injective).ne_zero 0⟩
  let v (p : Point K 2) (i : Fin 4) := eval p.rep (h i)
  have nz (p : Point K 2) : v p≠0 := by
    intro z
    obtain ⟨a,_,eq⟩ := binaryCubic_parameter_separation h hs p.rep 0 p.rep_ne_zero 0
      (fun i ↦ (congrFun z i).trans (zero_mul _).symm)
    exact p.rep_ne_zero (eq.trans (smul_zero _))
  let point (p : Point K 2) := Projectivization.mk K (v p) (nz p)
  have maps : Set.MapsTo point {p : Point K 2 | Height.mulHeight (fun i ↦ eval p.rep (N i))*
      Height.mulHeight (fun i ↦ eval p.rep (Q i))≤2*R} (atHeight (idealPoints I) (2*R)) := by
    intro p hp
    have cone : v p∈zeroLocus K I := by
      intro q hq
      have hq' : aeval (R:=K) p.rep (aeval h q)=0 := by rw [show aeval h q=0 from hq,map_zero]
      rw [comp_aeval_apply] at hq'
      exact hq'
    obtain ⟨a,scale⟩ := Projectivization.exists_smul_eq_mk_rep K (v p) (nz p)
    refine ⟨?_,?_⟩
    · change (Projectivization.mk K _ (nz p)).rep∈zeroLocus K I
      rw [←scale,Units.smul_def]
      exact homogeneous_zeroLocus_smul I hi.1 cone _
    · rw [show (point p).mulHeight=Height.mulHeight (v p) from Projectivization.mulHeight_mk _]
      let x (i : Fin n) := eval p.rep (N i)
      let y (i : Fin 2) := eval p.rep (Q i)
      let z (i : Fin n × Fin 2) := x i.1*y i.2
      have eq : v p=z ∘ (fun i ↦ (e i).val) := funext fun _ ↦ map_mul ..
      obtain ⟨nx,ny⟩ := pencilGraph_nonzero N Q full p.rep_ne_zero
      rw [eq]
      exact (Height.mulHeight_comp_le _ z).trans ((Height.mulHeight_fun_mul_eq nx ny).le.trans hp)
  have inj : Function.Injective point := by
    intro p q same
    obtain ⟨b,hb⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp same
    obtain ⟨a,_,eq⟩ := binaryCubic_parameter_separation h hs p.rep q.rep p.rep_ne_zero b
      (fun i ↦ (congrFun hb i).symm)
    rw [←p.mk_rep,←q.mk_rep]
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨a,eq.symm⟩
  have bound := curves I hi deg (2*R) (by linarith)
  refine ⟨Set.Finite.of_injOn maps inj.injOn bound.1,
    (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn _ maps inj.injOn bound.1)).trans (bound.2.trans_eq ?_)⟩
  norm_num only [Nat.cast_ofNat]
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by linarith : 0≤R),mul_assoc]

end DimensionGrowth.BinaryOutputCoordinates
