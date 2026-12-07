import tkinter as tk
from tkinter import simpledialog, messagebox
import os

class ClipboardToMarkdownApp:
    def __init__(self, root):
        self.root = root
        self.root.title("클립보드 -> 마크다운 변환기")
        self.root.geometry("500x400")

        # 저장 경로를 바탕화면의 Obsidian 폴더로 변경
        self.save_dir = r"C:\Users\Administrator\Desktop\Downloads"
        self.last_filename = "document" 

        self.text_area = tk.Text(self.root, wrap=tk.WORD, height=15)
        self.text_area.pack(padx=10, pady=10, fill=tk.BOTH, expand=True)

        btn_frame = tk.Frame(self.root)
        btn_frame.pack(pady=10)

        self.append_btn = tk.Button(btn_frame, text="클립보드 내용 이어붙이기", command=self.append_clipboard)
        self.append_btn.pack(side=tk.LEFT, padx=5)

        self.save_btn = tk.Button(btn_frame, text="MD 파일로 저장", command=self.save_to_md)
        self.save_btn.pack(side=tk.LEFT, padx=5)

    def append_clipboard(self):
        try:
            clipboard_text = self.root.clipboard_get()
            if clipboard_text:
                self.text_area.insert(tk.END, clipboard_text + "\n\n")
        except tk.TclError:
            messagebox.showwarning("경고", "클립보드에 텍스트가 없거나 복사되지 않았습니다.")

    def save_to_md(self):
        content = self.text_area.get("1.0", tk.END).strip()
        if not content:
            messagebox.showwarning("경고", "저장할 내용이 없습니다.")
            return

        filename = simpledialog.askstring(
            "파일 저장", 
            "MD 파일 이름을 입력하세요 (확장자 제외):", 
            initialvalue=self.last_filename
        )
        
        if filename:
            self.last_filename = filename
            
            # 지정된 Obsidian 폴더 경로와 파일 이름을 합침
            file_path = os.path.join(self.save_dir, f"{filename}.md")
            
            try:
                # 바탕화면에 Obsidian 폴더가 없으면 자동으로 생성
                os.makedirs(self.save_dir, exist_ok=True)
                
                with open(file_path, "w", encoding="utf-8") as f:
                    f.write(content)
                
                messagebox.showinfo("완료", f"성공적으로 저장되었습니다.\n경로: {file_path}")
                
                self.text_area.delete("1.0", tk.END)
                
            except Exception as e:
                messagebox.showerror("오류", f"파일을 저장하는 중 오류가 발생했습니다:\n{e}")

if __name__ == "__main__":
    root = tk.Tk()
    app = ClipboardToMarkdownApp(root)
    root.mainloop()