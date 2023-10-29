(* MP1 2023/2024 - dpll.ml *)

open List

(* fonctions utilitaires *)
(* ----------------------------------------------------------- *)
(* filter_map : ('a -> 'b option) -> 'a list -> 'b list
   disponible depuis la version 4.08.0 de OCaml dans le module List :
   pour chaque élément de `list', appliquer `filter' :
   - si le résultat est `Some e', ajouter `e' au résultat ;
   - si le résultat est `None', ne rien ajouter au résultat.
   Attention, cette implémentation inverse l'ordre de la liste *)
let filter_map filter list =
  let rec aux list ret =
    match list with
    | []   -> ret
    | h::t -> match (filter h) with
      | None   -> aux t ret
      | Some e -> aux t (e::ret)
  in aux list []

(* print_modele : int list option -> unit
   affichage du résultat *)
let print_modele: int list option -> unit = function
  | None   -> print_string "UNSAT\n"
  | Some modele -> print_string "SAT\n";
     let modele2 = sort (fun i j -> (abs i) - (abs j)) modele in
     List.iter (fun i -> print_int i; print_string " ") modele2;
     print_string "0\n"

(* ensembles de clauses de test *)
let exemple_3_12 = [[1;2;-3];[2;3];[-1;-2;3];[-1;-3];[1;-2]]
let exemple_7_2 = [[1;-1;-3];[-2;3];[-2]]
let exemple_7_4 = [[1;2;3];[-1;2;3];[3];[1;-2;-3];[-1;-2;-3];[-3]]
let exemple_7_8 = [[1;-2;3];[1;-3];[2;3];[1;-2]]
let systeme = [[-1;2];[1;-2];[1;-3];[1;2;3];[-1;-2]]
let coloriage = [
  [1;2;3];[4;5;6];[7;8;9];[10;11;12];[13;14;15];[16;17;18];
  [19;20;21];[-1;-2];[-1;-3];[-2;-3];[-4;-5];[-4;-6];[-5;-6];
  [-7;-8];[-7;-9];[-8;-9];[-10;-11];[-10;-12];[-11;-12];[-13;-14];
  [-13;-15];[-14;-15];[-16;-17];[-16;-18];[-17;-18];[-19;-20];
  [-19;-21];[-20;-21];[-1;-4];[-2;-5];[-3;-6];[-1;-7];[-2;-8];
  [-3;-9];[-4;-7];[-5;-8];[-6;-9];[-4;-10];[-5;-11];[-6;-12];
  [-7;-10];[-8;-11];[-9;-12];[-7;-13];[-8;-14];[-9;-15];[-7;-16];
  [-8;-17];[-9;-18];[-10;-13];[-11;-14];[-12;-15];[-13;-16];
  [-14;-17];[-15;-18]]

(* ----------------------------------------------------------- *)


(* simplifie : int -> int list list -> int list list 
   applique la simplification de l'ensemble des clauses en mettant
   le littéral l à vrai *)

let rec simplifie l clauses =
  let rec aux clauses' acc=
    match clauses' with 
    | []->acc
    | a::r -> if mem l a then aux r acc else
              if mem (-l) a then aux r ((filter_map (fun x -> if( x=(-l) ) then None else Some x)  a )::acc)
              else aux r (a::acc) 

            in aux clauses []


  
  

(* solveur_split : int list list -> int list -> int list option
   exemple d'utilisation de `simplifie' *)
(* cette fonction ne doit pas être modifiée, sauf si vous changez 
   le type de la fonction simplifie *)
let rec solveur_split clauses interpretation =
  (* l'ensemble vide de clauses est satisfiable *)
  if clauses = [] then Some interpretation else
  (* la clause vide n'est jamais satisfiable *)
  if mem [] clauses then None else
  (* branchement *) 
  let l = hd (hd clauses) in
  let branche = solveur_split (simplifie l clauses) (l::interpretation) in
  match branche with
  | None -> solveur_split (simplifie (-l) clauses) ((-l)::interpretation)
  | _    -> branche

(* tests *)
(*let () = print_modele (solveur_split systeme []) ;;
let () = print_modele (solveur_split coloriage []) ;;
print_newline();;*)

(* solveur dpll récursif *)
(* ----------------------------------------------------------- *)


(*fonctions auxilliares de pur*)


(*union_sorted : int list -> int list -> int list
    - retourne une liste d'une fusion de deux listes , triée.
    =teta() *)
  

  let union_sorted l1 l2 =
    let rec aux l1 l2 acc =
      match (l1,l2) with 
      |([],[])-> List.rev acc
      |([],_) -> List.rev_append acc l2
      |(_,[])->List.rev_append acc l1
      |(a1::r1,a2::r2)-> if a1<a2 then aux r1 l2 (a1::acc)
          else if a1>a2 then aux l1 r2 (a2::acc)
          else aux r1 r2 (a1::acc)
    in aux l1 l2 []
     

(*rechercheDicho : int ->int list-> bool
 fonction teste si x est present dans la liste l triée
 retourne true sinon false
   *)
let rechercheDicho x l=
  let rec aux d f =
    if f<=d then false else 
    let m= (d+f)/2 in 
    let tmp=List.nth l m in 
    if tmp = x then true 
    else if x<tmp then aux d (m-1)
    else aux (m+1) f
  in aux 0 (List.length l)



(* ensemble_propos : int list list ->int list 
    -retourne un ensemble de propositions qui apparait dans les clauses . 
    - l'ensemble retourné est une liste triée et sans répétition.
  *)

  
let rec ensemble_propos ll acc' =
  match ll with 
  |[] -> acc'
  |a::r -> ensemble_propos r (union_sorted a acc')



(* pur : int list list -> int
    - si `clauses' contient au moins un littéral pur, retourne
      ce littéral ;
    - sinon, lève une exception `Failure "pas de littéral pur"' *)  


let pur clauses =
  let list_propos=ensemble_propos clauses [] 
  in let rec aux l =
       match l with
       |[] -> failwith "pas de litteral pur"
       |a::r -> if(rechercheDicho (-a) list_propos) then aux r else a
  in aux list_propos
;;

(*let ()=Printf.printf "Test pur sur exemple 7_2 : %d \n" (pur exemple_7_2)
let ()=Printf.printf "Test pur sur exemple 7_4 : %d \n" (pur exemple_7_4)
let ()=Printf.printf "Test pur sur exemple 7_8 : %d \n" (pur exemple_7_8)
let ()=Printf.printf "Test pur sur exemple 3_12 : %d \n" (pur exemple_3_12)*)



(* unitaire : int list list -> int
    - si `clauses' contient au moins une clause unitaire, retourne
      le littéral de cette clause unitaire ;
    - sinon, lève une exception `Not_found' *)
let rec unitaire clauses =
match clauses with
  | [] -> raise Not_found
  | [[a]] -> a
  | h::t -> if List.length h = 1 then (List.hd h) else (unitaire t)

(*unitaire exemple_7_2;;*)

(*find_clause_min_length : int list list -> int list 
   fonction retourne la premiere clause de taille 2
   ou la clause de taille minimale*)
let rec find_clause_min_length clauses clause=
    match clauses with 
    | [] -> clause
    | a::r -> let length = List.length a in 
          if length = 2 then a 
          else if length < List.length clause
            then find_clause_min_length r a
          else
            find_clause_min_length r clause



(*choix_p -> int list list -> int 
   fonction qui retourne le premier element de la clause de taille minimale*)
let choix_p clauses =
  List.hd(find_clause_min_length (List.tl clauses) (List.hd clauses)) 
  

(* solveur_dpll_rec : int list list -> int list -> int list option *)
let rec solveur_dpll_rec clauses interpretation =
  if clauses=[] then Some interpretation 
  else
  if List.mem [] clauses then None 
  else

  let l=
  try (unitaire clauses) with 
  | Not_found -> try (pur clauses) with 
                |Failure _ -> (choix_p clauses)
  in 
  let branche=solveur_dpll_rec (simplifie l clauses) (l::interpretation) in
  match branche with 
  | None ->solveur_dpll_rec (simplifie (-l) clauses) ((-l)::interpretation)
  | _ -> branche
  
;;






(* tests *)
(* ----------------------------------------------------------- *)
(*print_string "test pour dpll_rec";;
print_newline();;
let () = print_modele (solveur_dpll_rec systeme []) ;;
let () = print_modele (solveur_dpll_rec coloriage []) ;;
print_newline();;*)

let () =
  let clauses = Dimacs.parse Sys.argv.(1) in
  print_modele (solveur_dpll_rec clauses [])
;;
  
