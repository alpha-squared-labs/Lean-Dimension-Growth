/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryPencilSlopeMoments
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareCoordinateSharp
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputCoordinateBox
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinaryHeightLayers

/-! Two free coefficient coordinates suffice when their pencil of binary
quadrics has a complete cubic graph. Its third translation direction and
the original binary projection may have arbitrarily large height. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.BinaryOutputCoordinates

def pencilNormal {k : Type} [Field k] {s : ℕ} (L : Vec k s →ₗ[k] Vec k 2) (i : Fin s) : Poly k 2 :=
  C (L.toMatrix' 0 i)*X 1-C (L.toMatrix' 1 i)*X 0

private theorem normal_dot {k : Type} [Field k] {s : ℕ} (L : Vec k s →ₗ[k] Vec k 2)
    (x : Vec k s) (t : Vec k 2) :
    (fun i ↦ eval t (pencilNormal L i)) ⬝ᵥ x=t 1*L x 0-t 0*L x 1 := by
  rw [←L.toMatrix'_mulVec x]
  simp only [pencilNormal,map_sub,map_mul,eval_X,eval_C,mulVec,dotProduct,Finset.mul_sum,
    ←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem dotFibre_box (K : Type) [Field K] [NumberField K] (d : ℕ) :
    ∃ c>(0:ℝ),∀ (u : Vec K (d+2)),u≠0 → ∀ (g : K) (B : ℝ),1≤B →
      CardBound {x∈integralBox K (d+2) B | u ⬝ᵥ x+g=0}
        (c*(B^d+B^(d+1)/Height.mulHeight u)) := by
  obtain ⟨c,one,pack⟩ := subspaceBox_height_count K (d+2)
  refine ⟨c,zero_lt_one.trans_le one,?_⟩
  intro u nz g B bo
  let S := {x∈integralBox K (d+2) B | u ⬝ᵥ x+g=0}
  by_cases ne : S.Nonempty
  swap
  · rw [show {x∈integralBox K (d+2) B | u ⬝ᵥ x+g=0}=∅ from Set.not_nonempty_iff_eq_empty.mp ne]
    exact ⟨Set.finite_empty,by simp;positivity⟩
  obtain ⟨z,hz⟩ := ne
  let V := (dotProductEquiv K _ u).ker
  have rk := (dotProductEquiv K _ u).finrank_ker_add_one_of_ne_zero ((dotProductEquiv K _).map_ne_zero_iff.mpr nz)
  rw [finrank_fin_fun] at rk
  have cap := pack V d (by change finrank K ↥(dotProductEquiv K _ u).ker=d+1;omega) z B bo
  rw [show planeHeight V=Height.mulHeight u from planeHeight_dotKernel u nz] at cap
  apply cap.subset
  rintro y ⟨hy,eq⟩
  refine ⟨?_,hy⟩
  change u ⬝ᵥ (y-z)=0
  rw [dotProduct_sub,sub_eq_zero]
  exact add_right_cancel (eq.trans hz.2.symm)

def pencilSolutions {K : Type} [Field K] [NumberField K] {s : ℕ} (L : Vec K s →ₗ[K] Vec K 2)
    (Q : Fin 2 → Poly K 2) (G : Vec K s → K) (B : ℝ) : Set (Vec K s × Vec K 2) :=
  {z | z.1∈integralBox K s B ∧ z.2∈integralBox K 2 B ∧ (fun i ↦ eval (L z.1) (Q i)) ⬝ᵥ z.2+G z.1=0}

theorem pencilSolutions_sharp (K : Type) [Field K] [NumberField K] (m : ℕ) :
    ∃ C>(0:ℝ),∀ (L : Vec K (m+3) →ₗ[K] Vec K 2),Function.Surjective L →
      ∀ (Q : Fin 2 → Poly K 2),(∀ i,(Q i).IsHomogeneous 2) → LinearIndependent K Q →
      completePencilGraph (pencilNormal L) Q → ∀ (G : Vec K (m+3) → K) (B : ℝ),1≤B →
      CardBound (pencilSolutions L Q G B) (C*B^(m+3)) := by
  classical
  obtain ⟨c,pc,free⟩ := dotFibre_box K 0
  obtain ⟨a,pa,source⟩ := dotFibre_box K (m+1)
  obtain ⟨b,pb,linear⟩ := linearBox K (m+3)
  obtain ⟨d,pd,e,pe,moments⟩ := pencilGraph_moments K (m+3)
  obtain ⟨o,_,outputs⟩ := pencilGraph_outputCount K
  let A := (3:ℝ)^finrank ℚ K
  let C := (a*(2*c))*(d+e)
  refine ⟨(b*A^2 + A^(m+3)*(2*c))+C,by unfold C A;positivity,?_⟩
  intro L onto Q quad ind full G B bo
  have bp := zero_lt_one.trans_le bo
  let H (x : Vec K (m+3)) (i : Fin 2) := eval (L x) (Q i)
  let S := pencilSolutions L Q G B
  let J (p : Point K 2) := Height.mulHeight (pencilValue Q p)
  let T (p : Point K 2) := Height.mulHeight (pencilValue (pencilNormal L) p)
  let slope (p : Point K 2) (x : Vec K (m+3)) := ∃ u : K,u≠0 ∧ L x=u • p.rep
  have units (p : Point K 2) : 0<J p ∧ 0<T p := ⟨Height.mulHeight_pos _,Height.mulHeight_pos _⟩
  have size (n : ℕ) : CardBound (integralBox K n B) (A^n*B^n) := by
    simpa [A] using supportedIntegralBox_count K (Finset.univ : Finset (Fin n)) bo
  have scale {p x} (h : slope p x) : H x≠0 ∧ Height.mulHeight (H x)=J p := by
    obtain ⟨u,nu,eq⟩ := h
    have eq' : H x=u^2 • pencilValue Q p := funext fun i ↦ by
      change eval (L x) (Q i)=u^2*eval p.rep (Q i)
      rw [eq,(quad i).eval_smul]
    rw [eq']
    exact ⟨smul_ne_zero (pow_ne_zero _ nu) (pencilGraph_nonzero _ Q full p.rep_ne_zero).2,
      Height.mulHeight_smul_eq_mulHeight _ (pow_ne_zero _ nu)⟩
  let centre := {z∈S | L z.1=0}
  have cb : CardBound centre ((b*A^2)*B^(m+3)) := by
    have rk := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at rk
    have k := linear L.ker m (by omega) B bo
    have cap := nested (fun _ : Vec K (m+3) ↦ integralBox K 2 B) k
      (by positivity : 0≤A^2*B^2) (fun _ _ ↦ size 2)
    exact (cap.weaken (le_of_eq (by ring))).subset fun z h ↦ ⟨⟨h.1.1,h.2⟩,h.1.2.1⟩
  let high := {z∈S | H z.1≠0 ∧ B≤Height.mulHeight (H z.1)}
  let F (x : Vec K (m+3)) := {u∈integralBox K 2 B | H x ⬝ᵥ u+G x=0}
  have fibre (x : Vec K (m+3)) (nz : H x≠0) : CardBound (F x) (c*(1+B/Height.mulHeight (H x))) := by
    simpa only [Nat.zero_add,pow_zero,pow_one] using free (H x) nz (G x) B bo
  have hb : CardBound high ((A^(m+3)*(2*c))*B^(m+3)) := by
    let X := {x∈integralBox K (m+3) B | H x≠0 ∧ B≤Height.mulHeight (H x)}
    have outer := (size (m+3)).subset (show X⊆integralBox K (m+3) B from fun _ h ↦ h.1)
    have inner (x) (hx : x∈X) : CardBound (F x) (2*c) := by
      have cost := mul_le_mul_of_nonneg_left ((div_le_one (Height.mulHeight_pos _)).mpr hx.2.2) pc.le
      exact (fibre x hx.2.1).weaken (by linarith)
    have bound := nested F outer (by positivity : 0≤2*c) inner
    exact (bound.weaken (le_of_eq (by ring))).subset fun z h ↦ ⟨⟨h.1.1,h.2⟩,h.1.2⟩
  let low := {p : Point K 2 | J p≤B}
  have fl : low.Finite := (outputs Q quad ind (fun p ↦ (pencilGraph_nonzero _ _ full p.rep_ne_zero).2) B bo).1.subset
    fun p h ↦ (show J p≤B from h).trans (by linarith : B≤2*B)
  let D := fl.toFinset
  have short (p) (h : p∈D) : J p≤B := fl.mem_toFinset.mp h
  let Z (p : Point K 2) := {z∈S | slope p z.1}
  have each (p : Point K 2) (small : J p≤B) : CardBound (Z p)
      ((a*(2*c))*(B^(m+2)*(J p)⁻¹ + B^(m+3)*(T p*J p)⁻¹)) := by
    let X := {x∈integralBox K (m+3) B | slope p x}
    have outer : CardBound X (a*(B^(m+1)+B^(m+2)/T p)) := by
      apply (source (pencilValue (pencilNormal L) p) (pencilGraph_nonzero _ _ full p.rep_ne_zero).1 0 B bo).subset
      rintro x ⟨mem,u,_,eq⟩
      refine ⟨mem,?_⟩
      rw [add_zero,show pencilValue (pencilNormal L) p ⬝ᵥ x=p.rep 1*L x 0-p.rep 0*L x 1 from normal_dot ..,eq]
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    have jp := (units p).1
    have inner (x) (hx : x∈X) : CardBound (F x) ((2*c)*(B/J p)) := by
      obtain ⟨nz,eq⟩ := scale hx.2
      have bound := fibre x nz
      rw [eq] at bound
      exact bound.weaken (by nlinarith only [mul_le_mul_of_nonneg_left ((one_le_div jp).mpr small) pc.le])
    have cap := nested F outer (by positivity : 0≤(2*c)*(B/J p)) inner
    have sub : Z p⊆{z : Vec K (m+3) × Vec K 2 | z.1∈X ∧ z.2∈F z.1} :=
      fun z hz ↦ ⟨⟨hz.1.1,hz.2⟩,hz.1.2⟩
    apply (cap.subset sub).weaken (le_of_eq ?_)
    simp only [div_eq_mul_inv,_root_.mul_inv_rev]
    ring
  let shortS := {z | ∃ p∈D,z∈Z p}
  have lowBound : CardBound shortS (C*B^(m+3)) := by
    have sub : shortS⊆⋃ p : D,Z p.val := by
      rintro z ⟨p,hp,hz⟩
      exact Set.mem_iUnion.mpr ⟨⟨p,hp⟩,hz⟩
    have fin := Set.finite_iUnion fun p : D ↦ (each p.val (short _ p.property)).1
    obtain ⟨sumJ,sumTJ⟩ := moments _ _ full quad ind B bo D short
    refine ⟨fin.subset sub,?_⟩
    calc _ ≤ ∑ p : D,((Z p.val).ncard : ℝ) := by
              exact_mod_cast (Set.ncard_le_ncard sub fin).trans (Set.ncard_iUnion_le_of_fintype (fun p : D ↦ Z p.val))
         _ ≤ ∑ p : D,(a*(2*c))*(B^(m+2)*(J p.val)⁻¹+B^(m+3)*(T p.val*J p.val)⁻¹) :=
              Finset.sum_le_sum (fun p _ ↦ (each p.val (short _ p.property)).2)
         _ = (a*(2*c))*(B^(m+2)*(∑ p∈D,(J p)⁻¹)+B^(m+3)*(∑ p∈D,(T p*J p)⁻¹)) := by
              rw [Finset.sum_coe_sort D (fun p ↦ (a*(2*c))*(B^(m+2)*(J p)⁻¹+B^(m+3)*(T p*J p)⁻¹)),←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
         _ ≤ (a*(2*c))*(B^(m+2)*(d*B)+B^(m+3)*e) :=
              mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left sumJ (by positivity))
                (mul_le_mul_of_nonneg_left sumTJ (by positivity))) (by positivity)
         _ = C*B^(m+3) := by dsimp only [C];ring
  apply (((cb.union hb).union lowBound).weaken (le_of_eq (by ring))).subset
  intro z hz
  by_cases zero : L z.1=0
  · exact Or.inl (Or.inl ⟨hz,zero⟩)
  let p := Projectivization.mk K (L z.1) zero
  obtain ⟨u,hu⟩ := Projectivization.exists_smul_eq_mk_rep K (L z.1) zero
  have sl : slope p z.1 := ⟨(u:K)⁻¹,inv_ne_zero u.ne_zero,by
    rw [←show (u:K) • L z.1=p.rep from hu,inv_smul_smul₀ u.ne_zero]⟩
  obtain ⟨nz,eq⟩ := scale sl
  rcases le_total B (J p) with tall|small
  · exact Or.inl (Or.inr ⟨hz,nz,eq.symm ▸ tall⟩)
  · exact Or.inr ⟨p,fl.mem_toFinset.mpr small,hz,sl⟩

end DimensionGrowth.BinaryOutputCoordinates
