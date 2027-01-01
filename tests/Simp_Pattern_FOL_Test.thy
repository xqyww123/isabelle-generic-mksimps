(* A pattern for a simp rule is read with the equalities of its object logic: in FOL = and \<longleftrightarrow>.
   Any failing check fails the build. *)

theory Simp_Pattern_FOL_Test
  imports FOL.FOL
begin

typedecl i
instance i :: \<open>term\<close> ..

consts f :: \<open>i \<Rightarrow> i\<close>  a :: i  P :: \<open>i \<Rightarrow> o\<close>  Q :: \<open>i \<Rightarrow> o\<close>

ML \<open>
local
  val ctxt = \<^context>;
  fun rule (a, t) = Thm.put_name_hint (a, 0) (Skip_Proof.make_thm \<^theory> t);
  val ctxt' = Simplifier.clear_simpset ctxt
    |> Simplifier.add_simps (map rule
     [("a1", \<^prop>\<open>f(f(a)) = a\<close>), ("a2", \<^prop>\<open>P(a) \<longleftrightarrow> Q(a)\<close>), ("a3", \<^prop>\<open>P(f(a))\<close>),
      ("a4", \<^prop>\<open>Q(a) \<Longrightarrow> f(a) = a\<close>), ("a5", \<^prop>\<open>f(a) = f(f(f(a))) \<longleftrightarrow> Q(a)\<close>)]);
  fun check (s, expected) =
    let
      val names =
        map (#1 o #1) (Simplifier.simps_matching ctxt' (Simplifier.read_simp_pattern ctxt' s));
    in
      if eq_set (op =) (expected, names) then ()
      else error ("Failed check: " ^ s ^ "\ngot: " ^ commas_quote names)
    end;
in
val _ = List.app check
 [("f(_) = _", ["a1", "a4"]), ("f(_) \<equiv> _", ["a1", "a4"]), ("f(f(_)) = a", ["a1"]),
  ("P(_) \<longleftrightarrow> _", ["a2", "a3"]), ("P(_) \<equiv> _", ["a2", "a3"]), ("P(_) \<longleftrightarrow> Q(_)", ["a2"]),
  ("P(_) \<longleftrightarrow> True", ["a3"]), ("Q(_) \<Longrightarrow> f(_) = _", ["a4"]),
  ("f(_) = f(_) \<longleftrightarrow> _", ["a5"]), ("f(_) = f(_)", [])];
end
\<close>

end
